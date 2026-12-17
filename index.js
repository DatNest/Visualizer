(() => {
'use strict';
const ID='visualizer', C=()=>SillyTavern.getContext();
const defaults=()=>({title:'Визуализатор', enabled:true, together:true, write:true, hide:true, html:'', endpoint:'', model:'', provider:'active', outputReplace:false, replacements:[], recentLimit:10, fields:[
{id:'scene',name:'Мгновение из истории',tag:'СЦЕНА',item:'',mode:'fresh',on:true,prompt:'Describe only the final visible moment in 1–2 Russian sentences. Include current location, lighting, each present character’s latest pose, physical position, visible expression and interaction. Never summarize earlier actions or infer thoughts.'},
{id:'wear',name:'Гардероб',tag:'ГАРДЕРОБ',item:'ОДЕЖДА',mode:'persist',on:true,prompt:'One full English outfit per physically present character, including persona. Preserve established clothes, footwear, accessories and visible damage or dirt until an actual change. Leave unknown outfits empty. Never invent clothing. Use established Russian nominative names.'},
{id:'npc',name:'НПС',tag:'ВНЕШНОСТЬ',item:'ВНЕШНОСТЬ',mode:'event',on:true,prompt:'Register only eligible secondary NPCs with new or corrected permanent visual facts. Exclude primary characters and anyone with an independent appearance profile. Never duplicate aliases or unchanged records. English visual tags, Russian nominative name. For canon use 1boy/1girl Name (Fandom), tags; original use 1boy/1girl original character, tags. Exclude clothes and temporary state. Omit block if no update.'}]});
const clone=x=>JSON.parse(JSON.stringify(x));
function store(){const c=C();return c.extensionSettings[ID]??={profiles:{default:defaults()}}}
function meta(){return C().chatMetadata[ID]??={profile:'default'}}
function enabled(){return meta().enabled!==false}
function profile(){const profiles=store().profiles;if(!Object.hasOwn(profiles,meta().profile)){meta().profile='default';C().saveMetadata?.()}return profiles[meta().profile]??profiles.default}
const save=()=>{C().saveSettingsDebounced?.(); C().saveMetadata?.()};
const esc=s=>String(s??'').replace(/[&<>"']/g,x=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[x]));
const rx=s=>s.replace(/[.*+?^${}()|[\]\\]/g,'\\$&');
const scope=()=>String(C().groupId??C().characterId)+'|'+String(C().getCurrentChatId?.()??'');
let running=false, busy=false, controller=null, scheduled=false, normalizing=false;
const selected=new Map();
const expandedChats=new Set();
const cached=new WeakMap();
const processedOutputs=new WeakMap();
const renderedCards=new WeakMap();
const frameCleanups=new WeakMap(),parkedCards=new WeakMap();
let lazyViewport=null, lazyScheduled=false;
const LAZY_MARGIN=300;
const markerBodies=new WeakMap();
// Everything Visualizer puts into or marks inside a message text.
const VZ_TEXT_NODES='.vz-root,.vz-marker,.vz-marker-gap,.vz-hidden,.vz-lazy-placeholder';
let renderRevision=0;
// The raw message is the source of truth. All readers and writers share these boundaries.
function fieldRanges(text,f){
    const tag=rx(f.tag);
    const source=f.item
        ? '^[ \\t]*⟦'+tag+'⟧[ \\t]*\\r?\\n([\\s\\S]*?)^[ \\t]*⟦/'+tag+'⟧[ \\t]*(?=\\r?$)'
        : '^[ \\t]*⟦'+tag+'⟧[ \\t]*([^\\r\\n]*)(?=\\r?$)';
    return [...text.matchAll(new RegExp(source,'gm'))];
}
// Process metadata payloads only; never rewrite story text, delimiters or templates.
function replacementRules(raw){
    if(!Array.isArray(raw))return [];
    return raw.filter(r=>r&&typeof r.find==='string'&&typeof r.replace==='string'&&r.find.length<=256&&r.replace.length<=1024&&!/[\r\n⟦⟧]/.test(r.replace)).slice(0,50).map(r=>({on:r.on!==false,find:r.find,replace:r.replace}));
}
function outputRules(p){return p.outputReplace?replacementRules(p.replacements).filter(r=>r.on&&r.find.length):[]}
function replaceOutput(value,rules){
    for(const rule of rules){
        const next=value.split(rule.find).join(rule.replace);
        if(next.length>100000&&next.length>value.length)throw Error('Замена слишком сильно увеличивает текст');
        value=next;
    }
    return value;
}
function normalizeMetadataText(text,p){
    const rules=outputRules(p);
    if(!rules.length||typeof text!=='string'||!text.includes('⟦'))return text;
    const ranges=p.fields.filter(f=>f.on).flatMap(f=>fieldRanges(text,f).map(m=>({f,m}))).sort((a,b)=>b.m.index-a.m.index);
    let boundary=text.length;
    for(const {f,m} of ranges){
        const end=m.index+m[0].length;
        if(end>boundary)continue;
        const offset=f.item?m[0].indexOf('\n')+1:m[0].length-m[1].length;
        const original=m[1];
        let value;
        if(f.item){
            const row=new RegExp('^([ \\t]*⟦'+rx(f.item)+':)([^⟧\\r\\n]+)(⟧[ \\t]*)([^\\r\\n]*)$');
            value=original.split(/(\r?\n)/).map(line=>{
                if(/^\r?\n$/.test(line))return line;
                const match=row.exec(line);
                if(match)return match[1]+(replaceOutput(match[2],rules).trim()||match[2])+match[3]+replaceOutput(match[4],rules);
                return line.trimStart().startsWith('⟦')?line:replaceOutput(line,rules);
            }).join('');
        }else value=replaceOutput(original,rules);
        const start=m.index+offset;
        text=text.slice(0,start)+value+text.slice(start+original.length);
        boundary=m.index;
    }
    return text;
}
// Process the completed model message itself, not just the generation end notification.
// Repeated receipt/render events for the same swipe must not apply non-idempotent rules twice.
function outputSignature(p){return JSON.stringify([fieldSignature(p),p.fields.map(f=>f.on),outputRules(p)])}
function rememberOutput(m,p,input,output,pendingRender=false){
    let records=processedOutputs.get(m);
    if(!records){records=new Map();processedOutputs.set(m,records)}
    const record={signature:outputSignature(p),input,output,pendingRender};
    records.set(m.swipe_id??0,record);
    return record;
}
function normalizeIncoming(m,p){
    if(!m||m.is_user||m.is_system||typeof m.mes!=='string'||!outputRules(p).length)return false;
    const raw=m.mes,previous=processedOutputs.get(m)?.get(m.swipe_id??0),signature=outputSignature(p);
    let next;
    if(previous?.signature===signature&&raw===previous.output)return false;
    if(previous?.signature===signature&&raw===previous.input)next=previous.output;
    else next=normalizeMetadataText(raw,p);
    rememberOutput(m,p,raw,next,next!==raw);
    if(next===raw)return false;
    m.mes=next;
    if(Array.isArray(m.swipes)&&m.swipe_id!=null)m.swipes[m.swipe_id]=next;
    cached.delete(m);
    return true;
}
function normalizeReceived(id,type,rendered=false){
    if(!enabled()||type==='first_message'||type==='impersonate'||type==='quiet')return false;
    // Render events can also be emitted while loading history; only use them for generation
    // or when a matching receipt already changed this message.
    const c=C(),i=Number(id);
    if(id==null||!Number.isInteger(i)||i<0)return false;
    const m=c.chat[i];
    if(!m||m.is_user||m.is_system)return false;
    const previous=processedOutputs.get(m)?.get(m.swipe_id??0);
    if(rendered&&!previous?.pendingRender&&!['normal','swipe','continue','append','appendFinal','regenerate','append_final','replace'].includes(type)&&!running)return false;
    try{
        const changed=normalizeIncoming(m,profile());
        if(rendered){
            const record=processedOutputs.get(m)?.get(m.swipe_id??0);
            if(record?.pendingRender&&record.output===m.mes){
                record.pendingRender=false;
                c.updateMessageBlock?.(i,m);
            }
        }
        if(changed)refresh();
        return changed;
    }catch(e){console.warn('[Visualizer] output replacement',e);notify(String(e.message??e),true);return false}
}
async function persistOutputReplacements(p,indices){
    if(normalizing||!enabled()||!outputRules(p).length)return 0;
    const c=C(),chat=scope(),changes=[];
    for(const i of indices){
        const m=c.chat[i];
        if(!m||m.is_user||m.is_system||typeof m.mes!=='string')continue;
        const original=m.mes,next=normalizeMetadataText(original,p);
        if(next!==original)changes.push({i,m,original,next,swipe:m.swipe_id,oldSwipe:m.swipes?.[m.swipe_id]});
    }
    if(!changes.length)return 0;
    if(!c.saveChat)throw Error('SillyTavern saveChat недоступен');
    normalizing=true;
    try{
        for(const x of changes){
            x.m.mes=x.next;
            if(x.m.swipes&&x.swipe!=null)x.m.swipes[x.swipe]=x.next;
            cached.delete(x.m);
        }
        try{await c.saveChat()}catch(e){
            for(const x of changes){
                if(x.m.mes===x.next&&x.m.swipe_id===x.swipe)x.m.mes=x.original;
                if(x.m.swipes&&x.swipe!=null&&x.m.swipes[x.swipe]===x.next)x.m.swipes[x.swipe]=x.oldSwipe;
                cached.delete(x.m);
            }
            throw e;
        }
        for(const x of changes)rememberOutput(x.m,p,x.original,x.next);
        if(scope()===chat){
            for(const x of changes)if(C().chat[x.i]===x.m&&x.m.mes===x.next)c.updateMessageBlock?.(x.i,x.m);
            refresh();
        }
        return changes.length;
    }finally{normalizing=false}
}
function parse(text,p){
    const out=Object.create(null);
    if(typeof text!=='string'||!text.includes('⟦'))return out;
    for(const f of p.fields){
        for(const match of fieldRanges(text,f)){
            if(!f.item){out[f.id]=match[1].trim();continue}
            const entries=Object.create(null);
            const pattern=new RegExp('^[ \\t]*⟦'+rx(f.item)+':([^⟧\\r\\n]+)⟧[ \\t]*([^\\r\\n]*)','gm');
            const rows=[...match[1].matchAll(pattern)];
            for(let i=0;i<rows.length;i++){
                const row=rows[i],name=row[1].trim();
                if(!name)continue;
                const tail=match[1].slice(row.index+row[0].length,rows[i+1]?.index??match[1].length);
                const continuation=tail.split(/\r?\n/).filter(line=>!line.trimStart().startsWith('⟦')).join(' ');
                entries[name]=(row[2]+continuation).replace(/\s+/g,' ').trim();
            }
            // A malformed nonempty block must not erase previously known state.
            if(rows.length||!match[1].trim())out[f.id]=entries;
        }
    }
    return out;
}
function strip(text,p){
    const ranges=p.fields.flatMap(f=>fieldRanges(text,f)).sort((a,b)=>b.index-a.index);
    let boundary=text.length;
    for(const m of ranges){
        const end=m.index+m[0].length;
        if(end>boundary)continue;
        text=text.slice(0,m.index)+text.slice(end);
        boundary=m.index;
    }
    return text.trimEnd();
}
function replaceField(text,f,block){
    const ranges=fieldRanges(text,f);
    if(!ranges.length)return text.trimEnd()+'\n\n'+block;
    let result=text;
    for(let i=ranges.length-1;i>=0;i--){
        const m=ranges[i];
        result=result.slice(0,m.index)+(i===0?block:'')+result.slice(m.index+m[0].length);
    }
    return result;
}
function fieldSignature(p){
    return JSON.stringify(p.fields.map(f=>[f.id,f.tag,f.item]));
}
function parsedMessage(m,p,signature){
    if(!m||typeof m.mes!=='string'||m.is_user||m.is_system)return {};
    let entry=cached.get(m);
    if(!entry||entry.text!==m.mes||entry.signature!==signature){
        entry={text:m.mes,signature,data:m.mes.includes('⟦')?parse(m.mes,p):{}};
        cached.set(m,entry);
    }
    return entry.data;
}
function snapshotsAt(indices,p,messages=C().chat){
    const result=new Map();
    if(!indices.length)return result;
    const wanted=new Set(indices),end=Math.min(Math.max(...indices),messages.length-1);
    const signature=fieldSignature(p);
    const state={};
    for(let i=0;i<=end;i++){
        const data=parsedMessage(messages[i],p,signature);
        for(const f of p.fields){
            if(!Object.hasOwn(data,f.id))continue;
            state[f.id]=f.mode==='event'?{...state[f.id],...data[f.id]}:data[f.id];
        }
        if(wanted.has(i))result.set(i,{...state});
    }
    return result;
}
function snapshot(end,p){return snapshotsAt([end],p).get(end)??{}}
function recentSnapshots(end,p){
    const messages=C().chat,signature=fieldSignature(p),indices=[];
    for(let i=Math.min(end,messages.length-1);i>=0&&indices.length<3;i--){
        const data=parsedMessage(messages[i],p,signature);
        if(p.fields.some(f=>f.on&&Object.hasOwn(data,f.id)))indices.push(i);
    }
    indices.reverse();
    const states=snapshotsAt(indices,p,messages);
    return indices.map(i=>{
        const state=states.get(i)??{};
        return Object.fromEntries(p.fields.filter(f=>f.on&&Object.hasOwn(state,f.id)).map(f=>[f.id,state[f.id]]));
    });
}
function recentPosts(end,p){
    const posts=[];
    for(let i=end;i>=0&&posts.length<2;i--){
        const m=C().chat[i];
        if(!m||m.is_system||typeof m.mes!=='string')continue;
        const text=strip(m.mes,p);
        if(text.trim())posts.push({name:m.name??(m.is_user?'User':'Character'),text});
    }
    return posts.reverse();
}
function instruction(p,history){
    return 'VISUAL METADATA ONLY. Do not advance the story or invent visual facts. Update the latest snapshot using the newest explicit visual changes in the roleplay. The snapshots below are chronological (oldest to newest); the newest is the baseline. Older snapshots are reference only, never restore superseded poses or clothing. Preserve established persistent details unless contradicted. Fresh fields describe only the final visible instant. Event fields output only new or corrected records, not the accumulated registry. Use exact delimiters, no markdown.\nPrevious snapshots (up to three): '+JSON.stringify(history)+'\n'+p.fields.filter(f=>f.on).map(f=>f.prompt+'\nFormat: '+(f.item?'⟦'+f.tag+'⟧\n⟦'+f.item+':Name⟧ value\n⟦/'+f.tag+'⟧':'⟦'+f.tag+'⟧ value')+(f.mode==='event'?' (omit if no changes)':' (full current snapshot)')).join('\n\n');
}
function inject(){
    const c=C(),p=profile();
    c.setExtensionPrompt?.(ID,enabled()&&p.provider==='active'&&p.together&&p.write?instruction(p,recentSnapshots(c.chat.length-1,p)):'',1,0,false);
}
function button(s,fn){const b=document.createElement('button');b.type='button';b.textContent=s;b.addEventListener('click',e=>{e.preventDefault();e.stopPropagation();try{fn(e)}catch(err){console.error('[Visualizer]',err);window.toastr?.error?.(String(err.message??err))}});return b}
function node(tag,cls,text){const e=document.createElement(tag);if(cls)e.className=cls;if(text!==undefined)e.textContent=text;return e}
function customHtml(html,title,state,i,p){
    const frame=document.createElement('iframe');
    frame.setAttribute('sandbox','allow-same-origin');
    frame.title=title;
    frame.className='vz-custom-frame';
    frame.style.height='1px';
    frame.setAttribute('scrolling','no');
    const template=document.createElement('template');
    template.innerHTML=html.replace(/\{\{title\}\}/g,()=>esc(title)).replace(/\{\{(\w+)\}\}/g,(_,k)=>esc(typeof state[k]==='string'?state[k]:JSON.stringify(state[k]??'')));
    // No scripts, network resources, inline event handlers or navigations.
    for(const e of template.content.querySelectorAll('script,iframe,object,embed,link,meta,base,form,svg,math,img,audio,video,source'))e.remove();
    for(const e of template.content.querySelectorAll('*')){
        for(const attr of [...e.attributes]){
            if(attr.name==='data-vz-action'||/^on/i.test(attr.name)||/^(src|srcset|href|action|formaction|ping|poster|background|srcdoc|xlink:href)$/i.test(attr.name))e.removeAttribute(attr.name);
        }
    }
    const bindings=[];
    for(const slot of template.content.querySelectorAll('[data-vz-field]')){
        const f=p.fields.find(x=>x.id===slot.dataset.vzField&&x.on);
        slot.replaceChildren();
        if(!f){slot.hidden=true;continue}
        const entries=f.item?Object.entries(state[f.id]??{}):[[null,state[f.id]]];
        const key=scope()+'|'+i+'|html|'+f.id;
        const make=(name,value)=>{
            const panel=node('div','vz-html-panel');
            const head=node('div','vz-html-person');
            head.append(node('span','',name??f.name));
            const edit=node('button','vz-html-edit','✎');edit.type='button';edit.title='Редактировать';edit.setAttribute('aria-label','Редактировать '+(name??f.name));
            head.append(edit);panel.append(head,node('p','vz-html-value',value||'Нет установленных сведений'));
            bindings.push([edit,()=>editField(i,f,state,name??undefined)]);
            return panel;
        };
        if(f.item&&entries.length){
            const tabs=node('div','vz-html-tabs'),panels=node('div','vz-html-panels');
            const choices=[];
            let current=selected.get(key)?.name;
            if(!entries.some(([n])=>n===current))current=entries[0][0];
            const activate=name=>{
                selected.set(key,{name});
                for(const [n,tab,panel] of choices){tab.setAttribute('aria-selected',String(n===name));panel.hidden=n!==name}
            };
            for(const [name,value] of entries){
                const tab=node('button','vz-html-tab',name);tab.type='button';const panel=make(name,value);
                tabs.append(tab);panels.append(panel);choices.push([name,tab,panel]);bindings.push([tab,()=>activate(name)]);
            }
            activate(current);slot.append(tabs,panels);
        }else slot.append(make(null,entries[0]?.[1]));
    }
    // Attach behavior from the trusted parent only; imported scripts never run.
    const callbacks=bindings.map(([el,fn],index)=>{el.dataset.vzAction=String(index);return fn});
    const wrapper=document.createElement('div');wrapper.append(template.content);
    const csp="default-src 'none'; style-src 'unsafe-inline'; form-action 'none'; base-uri 'none'";
    frame.srcdoc='<!doctype html><html><head><meta charset="utf-8"><meta http-equiv="Content-Security-Policy" content="'+csp+'"><style>html,body{background:transparent}body{margin:0}</style></head><body>'+wrapper.innerHTML+'</body></html>';
    frame.addEventListener('load',()=>{
        const doc=frame.contentDocument;if(!doc||!frame.isConnected)return;
        // Match the embedded document’s color scheme to avoid an opaque iframe canvas.
        frame.style.colorScheme=getComputedStyle(doc.documentElement).colorScheme||'normal';
        const resize=()=>{if(frame.isConnected){const height=Math.max(1,Math.ceil(doc.body.getBoundingClientRect().height));if(frame.style.height!==height+'px')frame.style.height=height+'px'}};
        doc.addEventListener('click',e=>{const target=e.target.closest('[data-vz-action]');if(target){e.preventDefault();callbacks[Number(target.dataset.vzAction)]?.();resize()}});
        // Rebind tab activation to the live document instead of the detached template.
        for(const slot of doc.querySelectorAll('[data-vz-field]')){
            const tabs=[...slot.querySelectorAll('.vz-html-tab')],panels=[...slot.querySelectorAll('.vz-html-panel')];
            tabs.forEach((tab,index)=>tab.addEventListener('click',e=>{
                e.stopPropagation();
                selected.set(scope()+'|'+i+'|html|'+slot.dataset.vzField,{name:tab.textContent});
                tabs.forEach((t,j)=>{t.setAttribute('aria-selected',String(index===j));panels[j].hidden=index!==j});
                resize();
            }));
        }
        doc.addEventListener('toggle',resize,true);
        const observer=new ResizeObserver(()=>{if(!frame.isConnected){observer.disconnect();return}resize()});
        observer.observe(doc.body);frameCleanups.set(frame,()=>observer.disconnect());resize();requestAnimationFrame(resize);
    },{once:true});
    return frame;
}
function iconButton(icon,label,action){
    const b=button('',action);
    b.className='vz-icon';
    b.title=label;
    b.setAttribute('aria-label',label);
    const svg=document.createElementNS('http://www.w3.org/2000/svg','svg');
    svg.setAttribute('viewBox','0 0 24 24');
    svg.setAttribute('fill','none');
    svg.setAttribute('stroke','currentColor');
    svg.setAttribute('stroke-width','1.6');
    svg.setAttribute('stroke-linecap','round');
    svg.setAttribute('stroke-linejoin','round');
    svg.setAttribute('aria-hidden','true');
    const paths={
        chevron:'M9 5l7 7-7 7',
        settings:'M12 8.5a3.5 3.5 0 1 0 0 7 3.5 3.5 0 0 0 0-7z M9.4 3.5h5.2l.7 2.4 2.2 1.3 2.4-.6 2.6 4.5-1.7 1.8v2.5l1.7 1.8-2.6 4.5-2.4-.6-2.2 1.3-.7 2.4H9.4l-.7-2.4-2.2-1.3-2.4.6-2.6-4.5 1.7-1.8v-2.5L1.5 11l2.6-4.5 2.4.6 2.2-1.3z',
        pencil:'M14.5 5.5l4 4M4 20l4.5-1 12-12a1.4 1.4 0 0 0 0-2l-2.5-2.5a1.4 1.4 0 0 0-2 0l-12 12L4 20z',
        sliders:'M4 7h16M4 17h16M9 4v6M15 14v6'
    };
    const path=document.createElementNS(svg.namespaceURI,'path');
    path.setAttribute('d',paths[icon]??paths.sliders);
    svg.append(path);
    b.append(svg);
    return b;
}
function choice(label,active,action){
    const b=button(label,action);
    b.className='vz-choice';
    b.setAttribute('aria-pressed',String(active));
    return b;
}
function disposeCard(root){
    if(!root)return;
    for(const frame of root.querySelectorAll('iframe')){frameCleanups.get(frame)?.();frameCleanups.delete(frame)}
}
function buildCard(root,i,p,state){
    disposeCard(root);
    root.replaceChildren();
    const chatKey=scope();
    const collapsed=!expandedChats.has(chatKey);
    root.classList.toggle('vz-collapsed',collapsed);
    root.classList.toggle('vz-custom',!!p.html);
    const head=node('header','vz-card-head');
    const toggle=button('',()=>{
        if(expandedChats.has(chatKey))expandedChats.delete(chatKey);
        else expandedChats.add(chatKey);
        render();
    });
    toggle.className='vz-collapse';
    toggle.setAttribute('aria-expanded',String(!collapsed));
    const chevron=iconButton('chevron','',()=>{}).firstElementChild;
    chevron.classList.add('vz-chevron');
    toggle.append(chevron,node('span','vz-title',p.title||'Визуализатор'));
    const gear=iconButton('sliders','Настройки визуализатора',settings);
    head.append(toggle,gear);
    root.append(head);
    if(collapsed)return;
    state??=snapshot(i,p);
    const content=node('div','vz-content');
    if(p.html){
        content.classList.add('vz-custom-content');
        content.append(customHtml(p.html,p.title,state,i,p));
        if(!p.html.includes('data-vz-field')){
            const edits=node('div','vz-chips vz-custom-edits');
            for(const f of p.fields.filter(x=>x.on)){
                const names=f.item?Object.keys(state[f.id]??{}):[];
                if(names.length){for(const name of names)edits.append(button('✎ '+f.name+' · '+name,()=>editField(i,f,state,name)))}
                else edits.append(button('✎ '+f.name,()=>editField(i,f,state)));
            }
            content.append(edits);
        }
    }else{
        const scene=p.fields.find(f=>f.id==='scene'&&f.on);
        if(scene){
            const section=node('section','vz-scene-section');
            section.append(fieldHeading(scene.name,()=>editField(i,scene,state)),node('p','vz-scene',state[scene.id]??'—'));
            content.append(section);
        }
        const fields=p.fields.filter(f=>f.on&&f.id!=='scene');
        if(fields.length){
            const section=node('section','vz-fields-section');
            const key=scope()+'|'+i;
            const sel=selected.get(key)??{};
            const field=fields.find(f=>f.id===sel.field)??fields[0];
            const tabs=node('div','vz-tabs');
            for(const f of fields){
                tabs.append(choice(f.name,f===field,()=>{
                    selected.set(key,{field:f.id});
                    buildCard(root,i,p,state);
                }));
            }
            section.append(tabs);
            const detail=node('div','vz-detail');
            const val=state[field.id];
            if(field.item){
                const names=Object.keys(val??{});
                const name=names.includes(sel.name)?sel.name:names[0];
                if(names.length){
                    const chips=node('div','vz-chips');
                    for(const n of names){
                        chips.append(choice(n,n===name,()=>{
                            selected.set(key,{field:field.id,name:n});
                            buildCard(root,i,p,state);
                        }));
                    }
                    detail.append(chips);
                }
                detail.append(fieldHeading(name??field.name,()=>editField(i,field,state,name)),
                    node('div','vz-value',val?.[name]||'Нет установленных сведений'));
            }else{
                detail.append(fieldHeading(field.name,()=>editField(i,field,state)),
                    node('div','vz-value',val||'Нет установленных сведений'));
            }
            section.append(detail);
            content.append(section);
        }
    }
    root.append(content);
}
function restoreMarkers(body){
    for(const n of body.querySelectorAll('.vz-marker'))n.replaceWith(document.createTextNode(n.textContent));
    for(const n of body.querySelectorAll('.vz-marker-gap,.vz-hidden'))n.classList.remove('vz-marker-gap','vz-hidden');
}
function compactMarkerGaps(body,markers){
    // Only touch blank layout belonging to marker lines. Never remove story text or widgets.
    const blockSelector='p,div,blockquote,li';
    const inlineSelector='span,b,strong,i,em,u,s,del,mark,small,sub,sup,font,abbr';
    const candidates=new Set();
    for(const marker of markers){
        let parent=marker.parentElement;
        while(parent&&parent!==body){
            if(parent.matches(blockSelector))candidates.add(parent);
            parent=parent.parentElement;
        }
    }
    candidates.add(body);
    const gaps=[];
    const hide=e=>{
        if(e===body||e.classList.contains('vz-marker-gap'))return;
        e.classList.add('vz-marker-gap');gaps.push(e);
    };
    function linesOf(container){
        const lines=[{marker:false,visible:false,br:null}];
        const line=()=>lines[lines.length-1];
        function visit(n){
            if(n.nodeType===Node.TEXT_NODE){
                if(n.nodeValue.trim())line().visible=true;
                return;
            }
            if(n.nodeType!==Node.ELEMENT_NODE)return;
            if(n.matches('.vz-marker,.vz-marker-gap')){
                line().marker=true;return;
            }
            if(n.matches('br')){
                line().br=n;lines.push({marker:false,visible:false,br:null});return;
            }
            if(n.matches(inlineSelector)){
                for(const child of n.childNodes)visit(child);
                return;
            }
            // Other elements may contain UI or visible block content.
            line().visible=true;
        }
        for(const n of container.childNodes)visit(n);
        return lines;
    }
    function compact(container){
        const lines=linesOf(container);
        if(!lines.some(l=>l.marker))return;
        if(container!==body&&lines.every(l=>!l.visible)){
            hide(container);return;
        }
        for(let i=0;i<lines.length;){
            if(lines[i].visible){i++;continue}
            const start=i;
            while(i<lines.length&&!lines[i].visible)i++;
            if(!lines.slice(start,i).some(l=>l.marker))continue;
            for(let j=start;j<i;j++)if(lines[j].br)hide(lines[j].br);
            if(i===lines.length&&start>0&&lines[start-1].br)hide(lines[start-1].br);
        }
    }
    const depth=e=>{let n=0;for(let p=e;p&&p!==body;p=p.parentElement)n++;return n};
    for(const container of [...candidates].sort((a,b)=>depth(b)-depth(a)))compact(container);
    // Markdown may insert standalone empty paragraphs next to a hidden metadata block.
    const blankParagraph=e=>e?.matches('p')&&!e.textContent.trim()&&[...e.querySelectorAll('*')].every(n=>n.matches('br,'+inlineSelector));
    for(const e of gaps.slice()){
        if(!e.matches(blockSelector))continue;
        for(const direction of ['previousElementSibling','nextElementSibling']){
            let sibling=e[direction];
            while(sibling&&(sibling.matches('.vz-marker-gap,br')||blankParagraph(sibling))){
                hide(sibling);sibling=sibling[direction];
            }
        }
    }
    return gaps;
}
function hideMarkers(body,tags){
    const walker=document.createTreeWalker(body,NodeFilter.SHOW_TEXT);
    const groups=[];let n;
    while(n=walker.nextNode()){
        if(!n.nodeValue.includes('⟦')||n.parentElement?.closest('script,style,textarea,pre,code,.vz-root,.vz-hidden,.vz-marker'))continue;
        groups.push(n);
    }
    const markers=[];
    for(const t of groups){
        const parts=t.nodeValue.split(/(⟦[^⟧\r\n]+⟧[^\r\n]*)/g);
        if(parts.length<2)continue;
        const frag=document.createDocumentFragment();
        for(const part of parts){
            const match=/^⟦\/?([^:⟧]+)(?::[^⟧]+)?⟧/.exec(part);
            if(match&&tags.has(match[1])){
                const span=node('span','vz-marker');span.textContent=part;span.hidden=true;
                markers.push(span);frag.append(span);
            }else frag.append(document.createTextNode(part));
        }
        t.replaceWith(frag);
    }
    return markers.concat(compactMarkerGaps(body,markers));
}
function syncMarkers(body,m,hide,tags,signature){
    const old=markerBodies.get(body);
    const raw=m?.mes??'';
    if(!hide||!raw.includes('⟦')){
        if(old||body.querySelector('.vz-marker,.vz-marker-gap,.vz-hidden'))restoreMarkers(body);
        markerBodies.delete(body);
        return;
    }
    if(old&&old.raw===raw&&old.signature===signature&&old.first===body.firstChild&&old.markers.every(n=>body.contains(n)))return;
    restoreMarkers(body);
    const markers=hideMarkers(body,tags);
    markerBodies.set(body,{raw,signature,first:body.firstChild,markers});
}
// The last N chat messages are eager; older mounted messages are viewport-driven.
function recentLimit(value){
    const n=Number(value);
    return value==null||value===''||!Number.isFinite(n)?10:Math.max(0,Math.min(200,Math.floor(n)));
}
function scheduleLazyRender(){
    if(lazyScheduled)return;
    lazyScheduled=true;
    requestAnimationFrame(()=>{lazyScheduled=false;if(!scheduled)render()});
}
function resetLazyViewport(){
    const old=lazyViewport;
    lazyViewport=null;
    if(!old)return;
    old.observer?.disconnect();
    old.mutations?.disconnect();
    if(old.fallback){old.root.removeEventListener('scroll',scheduleLazyRender);window.removeEventListener('resize',scheduleLazyRender)}
    old.targets.clear();
}
function viewportFor(root,chatKey){
    if(lazyViewport?.root===root&&lazyViewport.chatKey===chatKey)return lazyViewport;
    resetLazyViewport();
    const view={root,chatKey,targets:new Map(),observer:null,mutations:null,fallback:false};
    lazyViewport=view;
    if(typeof IntersectionObserver==='function'){
        view.observer=new IntersectionObserver(entries=>{
            if(lazyViewport!==view)return;
            let changed=false;
            for(const entry of entries){
                const target=view.targets.get(entry.target);
                if(!target)continue;
                if(target.near!==entry.isIntersecting){target.near=entry.isIntersecting;changed=true}
            }
            if(changed)scheduleLazyRender();
        },{root,rootMargin:LAZY_MARGIN+'px 0px',threshold:0});
    }else{
        view.fallback=true;
        root.addEventListener('scroll',scheduleLazyRender,{passive:true});
        window.addEventListener('resize',scheduleLazyRender,{passive:true});
    }
    // SillyTavern can insert previous pages of messages without a generation event.
    if(typeof MutationObserver==='function'){
        view.mutations=new MutationObserver(records=>{
            if(lazyViewport!==view)return;
            const isMessage=n=>n.nodeType===1&&(n.matches('.mes[mesid],.mes_text')||!!n.querySelector('.mes[mesid],.mes_text'));
            // SillyTavern's updateMessageBlock() and other extensions (HUD, translators,
            // formatters) replace the inside of .mes_text without any event: the card
            // and hidden markers vanish until a reload. React only when such a change
            // removed a Visualizer node or brought markers back, so clicks and
            // animations of other cards inside the text cost nothing. render() is
            // idempotent and discards the records of its own changes. The message
            // being streamed is left to GENERATION_ENDED.
            const ours=n=>n.nodeType===1&&(n.matches(VZ_TEXT_NODES)||!!n.querySelector(VZ_TEXT_NODES));
            const marked=n=>n.nodeType===3?n.nodeValue.includes('⟦'):n.nodeType===1&&n.textContent.includes('⟦');
            let streaming;
            const rewritten=r=>{
                if(![...r.removedNodes].some(ours)&&![...r.addedNodes].some(marked))return false;
                const t=r.target.nodeType===1?r.target:r.target.parentElement;
                if(!t?.closest||t.closest('.vz-root')||!t.closest('.mes[mesid] .mes_text'))return false;
                if(streaming===undefined)streaming=roleplayGenerating()?root.querySelector('.mes.last_mes'):null;
                return !streaming||t.closest('.mes')!==streaming;
            };
            if(records.some(r=>[...r.addedNodes,...r.removedNodes].some(isMessage))||records.some(rewritten))scheduleLazyRender();
            for(const r of records)for(const n of r.removedNodes){
                if(n.nodeType!==1||n.isConnected)continue;
                if(n.matches('.vz-root'))disposeCard(n);
                else for(const card of n.querySelectorAll('.vz-root'))disposeCard(card);
            }
        });
        view.mutations.observe(root,{childList:true,subtree:true});
    }
    return view;
}
function nearViewport(view,body){
    let target=view.targets.get(body);
    if(!target){
        target={near:false};view.targets.set(body,target);view.observer?.observe(body);
        const bounds=view.root.getBoundingClientRect(),rect=body.getBoundingClientRect();
        target.near=rect.bottom>=bounds.top-LAZY_MARGIN&&rect.top<=bounds.bottom+LAZY_MARGIN;
    }
    if(view.fallback){
        const bounds=view.root.getBoundingClientRect(),rect=body.getBoundingClientRect();
        target.near=rect.bottom>=bounds.top-LAZY_MARGIN&&rect.top<=bounds.bottom+LAZY_MARGIN;
    }
    return target.near;
}
function stopObserving(view,body){
    if(!view?.targets.has(body))return;
    view.observer?.unobserve(body);view.targets.delete(body);
}
function removeCard(root){
    if(root){disposeCard(root);root.remove()}
}
function parkCard(root,layoutKey){
    if(!root)return;
    const rect=root.getBoundingClientRect();
    if(rect.height>0){
        const spacer=node('div','vz-lazy-placeholder');
        spacer.setAttribute('aria-hidden','true');
        spacer.style.height=rect.height+'px';
        parkedCards.set(spacer,layoutKey);
        disposeCard(root);root.replaceWith(spacer);
    }else removeCard(root);
}
function render(){
    const c=C(),p=profile(),messages=c.chat,chatKey=scope(),active=enabled();
    const collapsed=!expandedChats.has(chatKey);
    const signature=fieldSignature(p),tags=new Set(p.fields.flatMap(f=>[f.tag,f.item]).filter(Boolean));
    const presentation=JSON.stringify([p.title,p.html,p.fields.map(f=>[f.id,f.name,f.mode,f.on])]);
    const start=Math.max(0,messages.length-recentLimit(p.recentLimit)),pending=[];
    const chatRoot=document.getElementById('chat');
    if(!chatRoot){resetLazyViewport();return}
    const view=viewportFor(chatRoot,chatKey),seen=new Set();
    for(const body of chatRoot.querySelectorAll('.mes[mesid] .mes_text')){
        const i=Number(body.closest('.mes[mesid]')?.getAttribute('mesid'));
        const m=messages[i];
        if(body.querySelector('textarea')){stopObserving(view,body);continue}
        syncMarkers(body,m,active&&p.hide,tags,signature);
        const existing=body.querySelector(':scope > .vz-root');
        let spacer=body.querySelector(':scope > .vz-lazy-placeholder');
        const layoutKey=JSON.stringify([chatKey,i,collapsed,signature,presentation]);
        if(spacer&&parkedCards.get(spacer)!==layoutKey){spacer.remove();spacer=null}
        if(!active||!m||m.is_user||m.is_system||typeof m.mes!=='string'||!m.mes.includes('⟦')){
            stopObserving(view,body);removeCard(existing);spacer?.remove();continue;
        }
        if(i<start){
            seen.add(body);
            if(!nearViewport(view,body)){
                parkCard(existing,layoutKey);
                continue;
            }
        }else stopObserving(view,body);
        if(!Object.keys(parsedMessage(m,p,signature)).length){
            removeCard(existing);spacer?.remove();continue;
        }
        const root=existing??node('section','vz-root');
        const old=renderedCards.get(root);
        const key=JSON.stringify([layoutKey,collapsed?0:renderRevision]);
        if(old?.key===key&&old.raw===m.mes)continue;
        pending.push({root,body,i,key,raw:m.mes,spacer});
    }
    for(const body of view.targets.keys())if(!seen.has(body)||!chatRoot.contains(body))stopObserving(view,body);
    const states=collapsed?new Map():snapshotsAt(pending.map(x=>x.i),p,messages);
    for(const {root,body,i,key,raw,spacer} of pending){
        root.dataset.vzMessage=String(i);
        buildCard(root,i,p,states.get(i));
        renderedCards.set(root,{key,raw});
        if(spacer?.parentNode===body)spacer.replaceWith(root);
        else if(root.parentNode!==body)body.append(root);
    }
    // Drop the mutation records of this render so it does not schedule itself again;
    // this pass already reflects the current DOM. Still free removed cards' frames.
    for(const r of view.mutations?.takeRecords()??[])for(const n of r.removedNodes){
        if(n.nodeType===1&&!n.isConnected&&n.matches('.vz-root'))disposeCard(n);
    }
}
function refresh(){
    if(scheduled)return;
    scheduled=true;
    requestAnimationFrame(()=>{
        scheduled=false;
        renderRevision++;
        // The generation hook prepares the prompt before SillyTavern assembles its request.
        // Do not walk the entire history just to display a chat.
        if(!running&&!roleplayGenerating())C().setExtensionPrompt?.(ID,'',1,0,false);
        render();syncMenu();
    });
}
function openDialog(d){
    const rgb=getComputedStyle(d).color.match(/^rgba?\(\s*([\d.]+)[,\s]+([\d.]+)[,\s]+([\d.]+)/i);
    const lightText=rgb?(.2126*Number(rgb[1])+.7152*Number(rgb[2])+.0722*Number(rgb[3])>140):true;
    d.style.setProperty('--vz-modal-base',lightText?'#202124':'#faf8fa');
    d.style.colorScheme=lightText?'dark':'light';
    d.addEventListener('click',e=>e.stopPropagation());try{d.showModal()}catch(e){d.setAttribute('open','');d.classList.add('vz-dialog-fallback')}d.focus()}
function pencil(fn){return iconButton('pencil','Редактировать поле',fn)}
function fieldHeading(label,fn){const h=node('div','vz-field-heading');h.append(node('span','',label),pencil(fn));return h}
function roleplayGenerating(){const stop=document.getElementById('mes_stop');return !!stop&&getComputedStyle(stop).display!=='none'&&stop.getClientRects().length>0}
function editField(i,f,state,name){const c=C(),m=c.chat[i];if(!m)return;const chat=scope(),original=m.mes,swipe=m.swipe_id,p=profile(),fieldSignature=JSON.stringify(f);document.querySelector('.vz-modal')?.remove();const d=node('dialog','vz-modal vz-editor');const h=node('div','vz-head');h.append(node('strong','',f.name+(name?' · '+name:'')),button('×',()=>d.close()));d.append(h);const note=node('p','vz-editor-note','Изменяется только служебная метка этого поста. Ролевой текст остаётся прежним.');d.append(note);state=snapshot(i,p);const existing=f.item?state[f.id]?.[name]:state[f.id];let nameInput;if(f.item&&!name){nameInput=node('input');nameInput.placeholder='Имя персонажа или записи';d.append(nameInput)}const input=node('textarea');input.value=existing??'';input.rows=6;input.setAttribute('aria-label',f.name);d.append(input);const footer=node('div','vz-editor-actions');const submit=button('Сохранить',async()=>{if(scope()!==chat||C().chat[i]!==m||m.mes!==original||m.swipe_id!==swipe||profile()!==p||JSON.stringify(f)!==fieldSignature){window.toastr?.warning?.('Пост или настройки изменились. Открой редактор заново.');return}if(i===C().chat.length-1&&roleplayGenerating()){window.toastr?.warning?.('Этот пост ещё генерируется. Сохрани изменения после завершения.');return}const value=input.value.replace(/[\r\n]+/g,' ').trim();const n=name??nameInput?.value.trim();if(/[⟦⟧]/.test(value)||(f.item&&(!n||/[\r\n⟦⟧]/.test(n)))){window.toastr?.error?.('Проверь имя и текст: служебные скобки недопустимы.');return}const own=parse(original,p);let v=value;if(f.item){v={...(f.mode==='event'?own[f.id]:state[f.id]),[n]:value}}const block=f.item?'⟦'+f.tag+'⟧\n'+Object.entries(v).map(([k,t])=>'⟦'+f.item+':'+k+'⟧ '+t).join('\n')+'\n⟦/'+f.tag+'⟧':'⟦'+f.tag+'⟧ '+v;const next=replaceField(original,f,block);submit.disabled=true;if(busy)controller?.abort();try{m.mes=next;if(m.swipes&&m.swipe_id!=null)m.swipes[m.swipe_id]=next;if(!c.saveChat)throw Error('SillyTavern saveChat недоступен');await c.saveChat();if(scope()===chat&&C().chat[i]===m){c.updateMessageBlock?.(i,m);refresh()}d.close()}catch(err){m.mes=original;if(m.swipes&&m.swipe_id!=null)m.swipes[m.swipe_id]=original;submit.disabled=false;window.toastr?.error?.(String(err.message??err));console.error('[Visualizer]',err)}});footer.append(button('Отмена',()=>d.close()),submit);d.append(footer);d.onclose=()=>d.remove();document.body.append(d);openDialog(d);input.focus()}
function notify(message,error=false){
    const toast=window.toastr;
    if(toast&&typeof toast[error?'error':'success']==='function')toast[error?'error':'success'](message);
    else alert(message);
}
function validateProfile(raw){
    if(!raw||typeof raw!=='object'||!Array.isArray(raw.fields)||!raw.fields.length)throw Error('В JSON нет списка полей профиля');
    const result=defaults();
    for(const key of ['title','html','endpoint','model','provider','connectionProfileId']){
        if(typeof raw[key]==='string')result[key]=raw[key];
    }
    for(const key of ['together','write','hide']){
        if(typeof raw[key]==='boolean')result[key]=raw[key];
    }
    result.recentLimit=recentLimit(raw.recentLimit);
    result.outputReplace=raw.outputReplace===true;
    result.replacements=replacementRules(raw.replacements);
    if(!['active','direct','connection'].includes(result.provider))result.provider='active';
    if(result.provider!=='active')result.together=false;
    const ids=new Set(),tags=new Set();
    result.fields=raw.fields.map(f=>{
        if(!f||typeof f!=='object'||typeof f.id!=='string'||!f.id||ids.has(f.id))throw Error('Некорректный или повторяющийся ID поля');
        if(['__proto__','constructor','prototype'].includes(f.id))throw Error('Недопустимый ID поля');
        if(typeof f.tag!=='string'||!/^[\p{L}\p{N}_-]+$/u.test(f.tag)||tags.has(f.tag))throw Error('Некорректная или повторяющаяся метка');
        if(typeof f.item!=='string'||(f.item&&!/^[\p{L}\p{N}_-]+$/u.test(f.item)))throw Error('Некорректная метка записи');
        if(typeof f.name!=='string'||typeof f.prompt!=='string')throw Error('Отсутствует название или промпт поля');
        ids.add(f.id);tags.add(f.tag);
        return {id:f.id,name:f.name,tag:f.tag,item:f.item,mode:['fresh','persist','event'].includes(f.mode)?f.mode:'fresh',on:f.on!==false,prompt:f.prompt};
    });
    return result;
}
function profileActions(dialog,p){
    const actions=node('div','vz-profile-actions');
    const file=node('input');file.type='file';file.accept='.json,application/json';file.hidden=true;
    file.addEventListener('change',async()=>{
        const chat=scope();
        try{
            const selectedFile=file.files?.[0];if(!selectedFile)return;
            if(selectedFile.size>2*1024*1024)throw Error('Файл слишком большой');
            const raw=JSON.parse(await selectedFile.text());
            const data=validateProfile(raw.profile??raw);
            if(scope()!==chat||!dialog.isConnected)return;
            let name=typeof raw.name==='string'&&raw.name.trim()?raw.name.trim():data.title||'Импортированный профиль';
            if(['__proto__','constructor','prototype'].includes(name))name='Импортированный профиль';
            const base=name;let i=2;
            while(Object.hasOwn(store().profiles,name))name=base+' ('+i+++')';
            store().profiles[name]=data;
            meta().profile=name;save();refresh();dialog.close();settings();notify('Профиль импортирован');
        }catch(e){notify(String(e.message??e),true)}finally{file.value=''}
    });
    actions.append(file,button('↓ Импорт JSON',()=>file.click()),button('↑ Экспорт JSON',()=>{
        const data=validateProfile(p);
        const blob=new Blob([JSON.stringify({name:meta().profile,profile:data},null,2)],{type:'application/json'});
        const url=URL.createObjectURL(blob),link=node('a');
        link.href=url;link.download='visualizer-profile.json';document.body.append(link);link.click();link.remove();setTimeout(()=>URL.revokeObjectURL(url),1000);
    }));
    const remove=button('Удалить профиль',()=>{
        const name=meta().profile;
        if(name==='default'||!Object.hasOwn(store().profiles,name))return;
        if(!confirm('Удалить профиль «'+name+'»? Чаты, использующие его, перейдут на стандартный профиль. Метки в постах сохранятся.'))return;
        delete store().profiles[name];
        meta().profile='default';
        save();refresh();dialog.close();settings();notify('Профиль удалён');
    });
    remove.disabled=meta().profile==='default';
    remove.title=remove.disabled?'Стандартный профиль нельзя удалить':'Удалить выбранный профиль';
    actions.append(remove);
    return actions;
}
function connectionService(){return C().ConnectionManagerRequestService}
function connectionProfiles(){try{return connectionService()?.getSupportedProfiles()??[]}catch{return []}}
function connectionControls(parent,p,dialog){
    const label=node('label','vz-setting');
    label.append(node('span','','Подключение трекера'));
    const provider=node('select');
    for(const [v,t] of [['active','Активное подключение'],['connection','Профиль подключения SillyTavern'],['direct','Прямой OpenAI-compatible API']]){
        const o=node('option','',t);o.value=v;o.selected=p.provider===v;provider.append(o);
    }
    provider.onchange=()=>{p.provider=provider.value;if(p.provider!=='active')p.together=false;save();refresh();dialog.close();settings()};
    label.append(provider);parent.append(label);
    if(p.provider==='connection'){
        const row=node('label','vz-setting');row.append(node('span','','Сохранённый профиль подключения'));
        const select=node('select');const placeholder=node('option','','Выберите профиль');placeholder.value='';select.append(placeholder);
        const profiles=connectionProfiles();
        for(const profile of profiles){const option=node('option','',profile.name);option.value=profile.id;select.append(option)}
        if(p.connectionProfileId&&!profiles.some(x=>x.id===p.connectionProfileId)){
            const missing=node('option','','Профиль недоступен');missing.value=p.connectionProfileId;select.append(missing);
        }
        select.value=p.connectionProfileId??'';
        select.onchange=()=>{p.connectionProfileId=select.value;save()};
        row.append(select);parent.append(row,node('small','','Отдельный запрос через выбранное подключение. Основное подключение ролевого чата не переключается.'));
        if(!profiles.length)parent.append(node('small','','Нет доступных профилей. Проверьте Connection Profiles в SillyTavern.'));
    }
}
async function requestViaProfile(p,prompt,signal){
    const service=connectionService();
    if(!service||!p.connectionProfileId)throw Error('Выберите доступный профиль подключения');
    const messages=[{role:'user',content:prompt}];
    const payload=typeof service.constructPrompt==='function'?service.constructPrompt(messages,p.connectionProfileId):messages;
    const data=await service.sendRequest(p.connectionProfileId,payload,2048,{stream:false,signal,extractData:true});
    const result=typeof data==='string'?data:data?.content;
    if(typeof result!=='string')throw Error('Профиль подключения не вернул текст');
    return result;
}
function outputReplacementControls(parent,p){
    p.replacements=replacementRules(p.replacements);
    const description=node('p','vz-editor-note','Меняет сами служебные данные после генерации. Ролевой текст и HTML-шаблон не меняются. Правила буквальные, выполняются сверху вниз для всех совпадений. Пустая замена удаляет символы; пробел сохраняется.');
    const master=node('label','vz-replace-toggle'),enabledInput=node('input');enabledInput.type='checkbox';enabledInput.checked=!!p.outputReplace;
    master.append(enabledInput,node('span','','Включить замены'));
    const controls=node('div','vz-replace-list');
    const changed=()=>{save();refresh()};
    enabledInput.onchange=()=>{p.outputReplace=enabledInput.checked;changed();draw()};
    const apply=button('Применить к текущему чату',async()=>{
        if(busy||normalizing||running||roleplayGenerating()){notify('Дождитесь окончания генерации.',true);return}
        if(!outputRules(p).length){notify('Нет активных правил.',true);return}
        if(!confirm('Перезаписать служебные метки активных вариантов сообщений текущего чата? Ролевой текст останется прежним. Повторное применение может изменить данные ещё раз.'))return;
        apply.disabled=true;
        try{const count=await persistOutputReplacements(p,C().chat.map((_,i)=>i));notify('Изменено сообщений: '+count)}
        catch(e){notify(String(e.message??e),true)}
        finally{apply.disabled=false}
    });
    function draw(){
        controls.replaceChildren();
        p.replacements.forEach((rule,index)=>{
            const card=node('div','vz-field vz-replace-rule'),head=node('div','vz-replace-row');
            const toggle=node('label','vz-replace-toggle'),check=node('input');
            check.type='checkbox';check.checked=rule.on;check.onchange=()=>{rule.on=check.checked;changed()};
            toggle.append(check,node('span','','Правило '+(index+1)));
            const move=delta=>{const target=index+delta;if(target<0||target>=p.replacements.length)return;[p.replacements[index],p.replacements[target]]=[p.replacements[target],p.replacements[index]];changed();draw()};
            const up=button('↑',()=>move(-1)),down=button('↓',()=>move(1)),remove=button('×',()=>{p.replacements.splice(index,1);changed();draw()});
            up.title='Выше';down.title='Ниже';remove.title='Удалить правило';up.disabled=index===0;down.disabled=index===p.replacements.length-1;
            head.append(toggle,up,down,remove);
            const fields=node('div','vz-replace-fields');
            for(const [key,label,max] of [['find','Найти',256],['replace','Заменить на',1024]]){
                const wrap=node('label','vz-setting');wrap.append(node('span','',label));
                const input=node('input');input.type='text';input.maxLength=max;input.value=rule[key];input.placeholder=key==='find'?'Например, $$':'Пусто = удалить';
                input.onchange=()=>{if(key==='replace'&&/[\r\n⟦⟧]/.test(input.value)){input.value=rule[key];notify('Служебные скобки и переносы строк в замене недопустимы.',true);return}rule[key]=input.value;changed()};
                wrap.append(input);
                if(key==='replace'){const hint=node('small','','');const updateHint=()=>{hint.textContent=rule.replace===''?'Пустая замена: удалить':/^ +$/.test(rule.replace)?'Обычные пробелы: '+rule.replace.length:''};const originalChange=input.onchange;input.onchange=()=>{originalChange();updateHint()};wrap.append(button('Обычный пробел',()=>{input.value=' ';rule.replace=' ';changed();updateHint()}),hint);updateHint()}
                fields.append(wrap);
            }
            card.append(head,fields);controls.append(card);
        });
        const add=button('+ Добавить правило',()=>{p.replacements.push({on:true,find:'',replace:''});changed();draw()});
        add.disabled=p.replacements.length>=50;
        controls.append(add);
        apply.disabled=!p.outputReplace;
    }
    draw();parent.append(description,master,controls,apply);
}
function settings(){const ctx=C();const chatId=ctx.getCurrentChatId?.();if(!chatId||!Array.isArray(ctx.chat)){const msg='Откройте чат, чтобы активировать настройки';if(window.toastr?.info)window.toastr.info(msg);else alert(msg);return}document.querySelector('.vz-modal')?.remove();const dialog=node('dialog','vz-modal'),p=profile();const h=node('div','vz-head');h.append(node('strong','','Настройки'),button('×',()=>dialog.close()));dialog.append(h);
const add=(parent,label,key,obj,kind,help)=>{const wrap=node('label','vz-setting'),row=node('span','vz-setting-label',label),q=button('?',()=>alert(help));row.append(q);wrap.append(row);const input=document.createElement(kind==='textarea'?'textarea':'input');if(kind==='check'){input.type='checkbox';input.checked=!!obj[key]}else{if(kind!=='textarea')input.type=kind==='password'?'password':'text';input.value=obj[key]??''}input.onchange=()=>{obj[key]=kind==='check'?input.checked:input.value;save();refresh()};wrap.append(input);parent.append(wrap);return input};
const section=(title)=>{const d=node('details','vz-settings-section');d.open=true;d.append(node('summary','',title));dialog.append(d);return d};
const a=section('Профиль и оформление');const ps=node('select');for(const n of Object.keys(store().profiles)){const o=node('option','',n);o.value=n;o.selected=n===meta().profile;ps.append(o)}ps.onchange=()=>{meta().profile=ps.value;save();dialog.close();settings();refresh()};a.append(ps,button('+ Профиль',()=>{const n=prompt('Название профиля');if(n&&!Object.hasOwn(store().profiles,n)){store().profiles[n]=clone(p);meta().profile=n;save();dialog.close();settings();refresh()}}));
a.append(profileActions(dialog,p));add(a,'Название','title',p,'text','Например: Хроники четырёх стихий.');add(a,'Собственный HTML','html',p,'textarea','Пустое поле наследует тему. Пример: <h3>{{title}}</h3><p>{{scene}}</p>. HTML изолирован, скрипты запрещены. Для интерактивного поля: <div data-vz-field="wear"></div>.');
const b=section('Подключение и метки');const together=add(b,'Отправлять вместе с постом','together',p,'check','Включено: промпт добавляется к ролевому запросу. Выключено: отдельный запрос после поста. Другой профиль подключения требует отдельного запроса.');together.disabled=p.provider!=='active';add(b,'Выводить метки в пост','write',p,'check','Добавляет метки в исходный текст для SP Imagen.');add(b,'Скрывать метки в чате','hide',p,'check','Скрываются только визуально. Расширения, читающие chat[i].mes, продолжают видеть их.');connectionControls(b,p,dialog);if(p.provider==='direct'){add(b,'Endpoint','endpoint',p,'text','Полный URL, например https://example.com/v1/chat/completions');add(b,'Модель','model',p,'text','ID модели, например gpt-4o-mini');const k=node('input');k.type='password';k.placeholder='API-ключ (только это устройство)';k.value=sessionStorage.getItem('vz-key')??'';k.onchange=()=>sessionStorage.setItem('vz-key',k.value);b.append(k);}
const performance=section('Производительность');performance.open=false;
const limitRow=node('label','vz-setting');
limitRow.append(node('span','vz-setting-label','Обрабатывать последних сообщений'));
const limit=node('input');limit.type='number';limit.min='0';limit.max='200';limit.step='1';limit.value=String(recentLimit(p.recentLimit));
limit.onchange=()=>{p.recentLimit=recentLimit(limit.value);limit.value=String(p.recentLimit);save();refresh()};
limitRow.append(limit,node('small','','Старые карточки создаются при приближении к экрану и освобождают HTML вне его. 0 — все карточки только при прокрутке. История состояния сохраняется.'));
performance.append(limitRow);
const replacements=section('Замены в итоговых данных');replacements.open=false;outputReplacementControls(replacements,p);
const d=section('Поля и промпты');for(const f of p.fields){const card=node('div','vz-field');add(card,'Активно','on',f,'check','Отключает поле без удаления.');add(card,'Название','name',f,'text','Название вкладки. Например: Предметы.');add(card,'Метка блока','tag',f,'text','Например: ПРЕДМЕТЫ. Без скобок.');add(card,'Метка записи','item',f,'text','Например: ПРЕДМЕТ. Пусто — единая строка.');const mode=node('select');for(const [v,t] of [['fresh','↻ Новый снимок'],['persist','↔ Полное состояние'],['event','+ Только изменения']]){const o=node('option','',t);o.value=v;o.selected=f.mode===v;mode.append(o)}mode.onchange=()=>{f.mode=mode.value;save();refresh()};card.append(mode,button('?',()=>alert('Новый снимок — актуальные позы. Полное состояние — сохраняй одежду до изменения. Только изменения — регистрация NPC.')));add(card,'Промпт','prompt',f,'textarea','Опиши только видимые свойства, например: Track visible held objects.');if(!['scene','wear','npc'].includes(f.id))card.append(button('Удалить',()=>{if(confirm('Удалить поле?')){p.fields=p.fields.filter(x=>x!==f);save();dialog.close();settings();refresh()}}));d.append(card)}d.append(button('+ Добавить поле',()=>{p.fields.push({id:crypto.randomUUID(),name:'Новое поле',tag:'ПОЛЕ_'+p.fields.length,item:'ЗАПИСЬ',mode:'fresh',on:true,prompt:'Track only established visible details.'});save();dialog.close();settings();refresh()}));dialog.append(button('Готово',()=>dialog.close()));dialog.onclose=()=>dialog.remove();document.body.append(dialog);openDialog(dialog)}
async function separate(){const c=C(),p=profile();if(busy||!enabled()||(p.provider==='active'&&p.together)||!p.write)return;const i=c.chat.length-1,m=c.chat[i];if(!m||m.is_user||m.is_system||Object.keys(parse(m.mes,p)).length)return;const s=scope(),original=m.mes,swipe=m.swipe_id;busy=true;const request=new AbortController();controller=request;try{const prompt=instruction(p,recentSnapshots(i-1,p))+'\nReturn ONLY metadata for this completed scene. The two most recent roleplay posts, oldest to newest:\n'+JSON.stringify(recentPosts(i,p));let result;if(p.provider==='connection'){result=await requestViaProfile(p,prompt,request.signal)}else if(p.provider==='direct'){const response=await fetch(p.endpoint,{method:'POST',headers:{'Content-Type':'application/json','Authorization':'Bearer '+(sessionStorage.getItem('vz-key')??'')},body:JSON.stringify({model:p.model,messages:[{role:'user',content:prompt}]}),signal:request.signal});if(!response.ok)throw Error('HTTP '+response.status);result=(await response.json()).choices[0].message.content}else{if(!c.generateQuietPrompt)throw Error('Active connection unavailable');result=await c.generateQuietPrompt({quietPrompt:prompt})}if(request.signal.aborted||!enabled()||scope()!==s||profile()!==p||C().chat[i]!==m||m.mes!==original||m.swipe_id!==swipe)return;const parsed=parse(normalizeMetadataText(result,p),p),blocks=[];for(const f of p.fields.filter(x=>x.on)){const v=parsed[f.id];if(v===undefined)continue;blocks.push(f.item?'⟦'+f.tag+'⟧\n'+Object.entries(v).map(([n,t])=>'⟦'+f.item+':'+n+'⟧ '+t).join('\n')+'\n⟦/'+f.tag+'⟧':'⟦'+f.tag+'⟧ '+v)}if(!blocks.length)throw Error('No valid metadata');m.mes=original.trimEnd()+'\n\n'+blocks.join('\n');rememberOutput(m,p,m.mes,m.mes);if(m.swipes&&m.swipe_id!=null)m.swipes[m.swipe_id]=m.mes;await c.saveChat?.();c.updateMessageBlock?.(i,m);refresh()}catch(e){if(!request.signal.aborted&&e.name!=='AbortError'){console.warn('[Visualizer]',e);notify(String(e.message??e),true)}}finally{busy=false;controller=null}}
function syncMenu(){const check=document.getElementById('vz-chat-enabled');if(check){check.checked=enabled();check.disabled=typeof C().getCurrentChatId==='function'&&!C().getCurrentChatId();}}
function init(){const c=C();store();const menu=document.querySelector('#extensions_settings2')??document.querySelector('#extensions_settings');if(menu&&!document.getElementById('vz-menu')){const panel=node('div','vz-menu inline-drawer');panel.id='vz-menu';const head=node('div','inline-drawer-toggle inline-drawer-header');head.tabIndex=0;head.setAttribute('role','button');head.setAttribute('aria-expanded','false');head.append(node('b','','◉ Визуализатор'),node('div','inline-drawer-icon fa-solid fa-circle-chevron-down down'));const content=node('div','vz-menu-content');content.hidden=true;const toggle=()=>{content.hidden=!content.hidden;head.setAttribute('aria-expanded',String(!content.hidden));const icon=head.lastElementChild;icon.classList.toggle('fa-circle-chevron-down',content.hidden);icon.classList.toggle('fa-circle-chevron-up',!content.hidden)};head.addEventListener('click',e=>{e.stopPropagation();toggle()});head.addEventListener('keydown',e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();toggle()}});const label=node('label','vz-menu-check');const check=node('input');check.type='checkbox';check.id='vz-chat-enabled';check.onchange=()=>{meta().enabled=check.checked;if(!check.checked)controller?.abort();save();refresh()};label.append(check,node('span','','Включить в этом чате'));const b=button('⚙ Настройки',settings);b.className='menu_button vz-menu-settings';b.id='vz-settings-button';content.append(label,b);panel.append(head,content);menu.append(panel);syncMenu()}const bus=c.eventSource,types=c.eventTypes??c.event_types;for(const name of ['CHAT_CHANGED','MESSAGE_EDITED','MESSAGE_UPDATED','MESSAGE_SWIPED','MESSAGE_DELETED','MESSAGE_RECEIVED','CHARACTER_MESSAGE_RENDERED','MORE_MESSAGES_LOADED','GENERATION_STARTED','GENERATION_ENDED','GENERATION_STOPPED']){if(!types?.[name])continue;bus.on(types[name],(type,options,dryRun)=>{if(name==='CHAT_CHANGED'){resetLazyViewport();controller?.abort();selected.clear();document.querySelector('.vz-modal')?.close();running=false}if(name==='MESSAGE_RECEIVED'){normalizeReceived(type,options);refresh();return}if(name==='CHARACTER_MESSAGE_RENDERED'){normalizeReceived(type,options,true);refresh();return}if(name==='MESSAGE_EDITED'){
    const id=Number(type),m=C().chat[id];
    if(m)cached.delete(m);
    if(busy)controller?.abort();
    // SillyTavern is still replacing the editor DOM; MESSAGE_UPDATED follows.
    return;
}if(name==='MESSAGE_UPDATED'||name==='MESSAGE_SWIPED'||name==='MESSAGE_DELETED'||name==='CHARACTER_MESSAGE_RENDERED'||name==='MORE_MESSAGES_LOADED'||name==='CHAT_CHANGED'){
    refresh();return;
}if(name==='GENERATION_STARTED'){if(busy||dryRun||type==='quiet'||type==='impersonate')return;running=true;inject();return}const finished=name==='GENERATION_ENDED'||name==='GENERATION_STOPPED';const wasRunning=running;if(finished)running=false;if(!running||!roleplayGenerating())refresh();if(name==='GENERATION_ENDED'&&wasRunning&&!busy){const p=profile();if(p.provider==='active'&&p.together&&p.write){if(!types?.MESSAGE_RECEIVED&&!types?.CHARACTER_MESSAGE_RENDERED){const i=C().chat.length-1;if(normalizeReceived(i,'normal',true))void Promise.resolve(C().saveChat?.()).catch(e=>notify(String(e.message??e),true))}}else void separate()}})}refresh()}
if(document.readyState==='loading')document.addEventListener('DOMContentLoaded',init,{once:true});else init();
})();