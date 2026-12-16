const fs=require('node:fs'),vm=require('node:vm'),assert=require('node:assert/strict');
const filename=process.argv[2];let src=fs.readFileSync(filename,'utf8');
const nodes=new Map();
class El {
 constructor(){this.value='';this.checked=false;this.disabled=false;this.textContent='';this.innerHTML='';this.scrollTop=0;this.type='';this.open=false;this.classList={contains:()=>true,toggle(){},add(){},remove(){}};}
 setAttribute(){} focus(){} querySelector(){return null}
}
class Input extends El{};class Select extends El{};class Button extends El{};class Textarea extends El{};class Details extends El{}
const id=s=>'cg-mass-sorter-ft-'+s;
for(const [suffix,c] of Object.entries({query:Input,role:Select,logic:Select,source:Select,case:Input,'kana-case':Input,mode:Select,'aliases-enabled':Input,typo:Input,'custom-aliases':Textarea,'expand-results':Input,'search-btn':Button,'search-cancel':Button,'query-reset':Button,'export-results':Button,results:El,activity:El,diagnostics:Details,'db-status':El}))nodes.set(id(suffix),new c());
nodes.set('cg-mass-sorter-fulltext',new El());
const q=nodes.get(id('query')), host=nodes.get(id('results')), activity=nodes.get(id('activity'));
for(const [n,v] of Object.entries({role:'all',logic:'and',source:'all',mode:'literal'}))nodes.get(id(n)).value=v;
nodes.get(id('expand-results')).type='checkbox';
let docs=Array.from({length:350},(_,i)=>({id:'chat-'+i,title:'Chat '+i,source:i%2?'project':'normal',createTime:i,updateTime:i,messages:Array.from({length:4},(_,j)=>({index:j,role:j%2?'assistant':'user',text:'テスト apple '+(i===1?'banana ':'')+'camera'}))}));
let delay=0, metaDelay=0, readDelay=0;
let errors=[];
let test;
const sandbox={console,URL,location:{origin:'https://chatgpt.com'},localStorage:{getItem:()=>null,setItem(){},removeItem(){}},window:{addEventListener(){}},document:{getElementById:x=>nodes.get(x)||null,querySelectorAll:()=>[]},HTMLInputElement:Input,HTMLSelectElement:Select,HTMLButtonElement:Button,HTMLTextAreaElement:Textarea,HTMLDetailsElement:Details,HTMLElement:El,queueMicrotask,setTimeout,clearTimeout,fixture:{scope:async()=> 'mock::personal',meta:async()=>{if(metaDelay)await new Promise(r=>setTimeout(r,metaDelay));return docs;},iterate:async(scope,visitor)=>{for(const doc of docs){if(delay)await new Promise(r=>setTimeout(r,delay));if(visitor(doc)===false)break;}},get:async(scope,id)=>{if(readDelay)await new Promise(r=>setTimeout(r,readDelay));return docs.find(d=>d.id===id)},toast:(...a)=>errors.push(a)}};
src=src.replace('  boot();\n})();',`  currentFullTextScope=fixture.scope; getFullTextMeta=fixture.meta; iterateFullTextDocs=fixture.iterate; getFullTextDocument=fixture.get; toast=fixture.toast;
globalThis.test={state,requestFullTextSearch,runFullTextSearch,stopFullTextSearch,clearFullTextSearchForEmptyQuery,closeFullTextPanel,renderFullTextSearchResults,toggleExpandedFullTextResult,toggleBulkExpandedFullTextResults,updateFullTextSearchControls,sortFullTextSearchResults};})();`);
vm.createContext(sandbox);vm.runInContext(src,sandbox);test=sandbox.test;
async function idle(){for(let i=0;i<5000;i++){if(!test.state.fullTextSearchRunning&&!test.state.fullTextSearchPending){await new Promise(r=>setTimeout(r,0));if(!test.state.fullTextSearchRunning)return;}await new Promise(r=>setTimeout(r,1));}throw Error('never idle')}
async function search(value){q.value=value;test.requestFullTextSearch();await idle()}
(async()=>{
await search('apple');assert.equal(test.state.fullTextSearchResults.length,350);assert.equal((host.innerHTML.match(/<article /g)||[]).length,200);assert.ok(host.innerHTML.includes('さらに表示'));assert.ok(!host.innerHTML.includes('disabled>一致'));console.log('PASS 350 matches / cap 200 / expansion enabled');
await search('banana');assert.equal(test.state.fullTextSearchResults.length,1);const item=test.state.fullTextSearchResults[0];await test.toggleExpandedFullTextResult(item.id);assert.ok(host.innerHTML.includes('プレビューに戻す'));await test.toggleExpandedFullTextResult(item.id);assert.ok(host.innerHTML.includes('一致4件を全部表示'));console.log('PASS individual expand/collapse');
await test.toggleBulkExpandedFullTextResults(true);assert.ok(host.innerHTML.includes('プレビューに戻す'));await test.toggleBulkExpandedFullTextResults(false);assert.ok(!host.innerHTML.includes('プレビューに戻す'));console.log('PASS bulk expand/collapse');
await search('nonexistent');assert.equal(test.state.fullTextSearchResults.length,0);assert.ok(!host.innerHTML.includes('検索しています'));assert.ok(activity.textContent.includes('0件'));console.log('PASS zero matches');
nodes.get(id('source')).value='project';await search('apple');assert.equal(test.state.fullTextSearchResults.length,175);nodes.get(id('source')).value='all';console.log('PASS source filter');
test.state.settings.fullTextResultSort='updated_asc';test.sortFullTextSearchResults();assert.equal(test.state.fullTextSearchResults[0].id,'chat-1');console.log('PASS sort');
delay=1;q.value='apple';test.requestFullTextSearch();q.value='banana';test.requestFullTextSearch();await idle();assert.equal(test.state.fullTextSearchResults.length,1);console.log('PASS rapid input latest query wins');
q.value='apple';test.requestFullTextSearch();q.value='banana';test.requestFullTextSearch();test.stopFullTextSearch();await idle();assert.ok(activity.textContent.includes('検索を停止しました'));assert.ok(!host.innerHTML.includes('検索しています'));console.log('PASS stop pending query');
metaDelay=20;q.value='apple';test.requestFullTextSearch();await new Promise(r=>setTimeout(r,2));q.value='';test.clearFullTextSearchForEmptyQuery();await idle();assert.equal(test.state.fullTextSearchResults.length,0);assert.ok(activity.textContent.includes('検索語を入力'));assert.ok(!host.innerHTML.includes('検索しています'));console.log('PASS clear during metadata fetch');
q.value='apple';test.requestFullTextSearch();test.closeFullTextPanel();await idle();assert.equal(q.value,'');assert.equal(test.state.fullTextSearchResults.length,0);console.log('PASS close during search');
test.state.fullTextTransferRunning=true;test.updateFullTextSearchControls();assert.equal(q.disabled,true);test.state.fullTextTransferRunning=false;test.updateFullTextSearchControls();assert.equal(q.disabled,false);console.log('PASS transfer disables/re-enables query');
docs=[];delay=0;metaDelay=0;await search('apple');assert.ok(activity.textContent.includes('本文DBが空'));assert.ok(!host.innerHTML.includes('検索しています'));console.log('PASS empty DB');
assert.equal(errors.length,0);console.log('PASS no unexpected errors');
})().catch(e=>{console.error(e);process.exitCode=1});
