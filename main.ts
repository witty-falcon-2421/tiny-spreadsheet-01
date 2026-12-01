import{mkdirSync as a,readdirSync as b,readFileSync as c,writeFileSync as d}from"node:fs";
const E=v=>v&&v.e,e=t=>({e:t}),V=e("#VALUE!"),H=e("#DIV/0!"),F=e("#REF!"),M=e("#NAME?"),K=e("#N/A"),U=e("#NUM!"),Q=e("#CIRC!"),
N=v=>{if(E(v))return v;if(v==null)return 0;if(typeof v!="string")return+v;let s=v.trim(),p=s.endsWith("%");p&&(s=s.slice(0,-1));return/^[+-]?(\d+\.?\d*|\.\d+)([eE][+-]?\d+)?$/.test(s)?Number(s)/100**p:V},
T=v=>E(v)?v:v==null?"":typeof v=="string"?v:typeof v=="boolean"?v?"TRUE":"FALSE":+v.toPrecision(15)+"",
B=v=>{if(E(v))return v;if(typeof v!="string")return v==null?!1:!!v;return{TRUE:true,FALSE:false}[v.toUpperCase()]??V},
O=v=>"nsb".indexOf((typeof v)[0]),
Z=(v,w)=>v==null?(typeof w=="number"?0:typeof w=="string"?"":false):v,
D=(a,b)=>a<b?-1:a>b?1:0,
C=(a,b)=>{a=Z(a,b);b=Z(b,a);const x=O(a),y=O(b);if(x!=y)return x-y;return x==1?D(a.toLowerCase(),b.toLowerCase()):D(a,b)},
J=v=>{const n=N(v);return E(n)?n:Math.trunc(n)},
LK=(L,v,t)=>{let f=-1;for(let i=0;i<L.length;i++){const x=L[i];if(x==null||E(x)||O(x)!=O(v))continue;const c=C(x,v);if(!t&&!c)return i;if(t&&c*t>0)break;if(t)f=i}return f};
let R;
function P(s){
const TOK=/\s*(?:(\d+\.?\d*)|("(?:[^"]|"")*")|(\$?[A-Z]\$?\d+(?::\$?[A-Z]\$?\d+)?)(?![\w.(])|([A-Za-z]\w*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const t=[];let m,i=0;
while(m=TOK.exec(s))t.push(m);
const o=()=>t[i]?.[5];
const bin=(n,ps)=>{let a=n();while(ps.includes(t[i]?.[5]))a=[3,t[i++][5],a,n()];return a};
const pr=()=>{
const g=t[i++];
if(!g)return[0,0];
if(g[1])return[0,+g[1]];
if(g[2])return[0,g[2].slice(1,-1).replaceAll('""','"')];
if(g[3]){
const q=g[3].replaceAll("$","").split(":").map(s=>[s.charCodeAt(0)-64,+s.slice(1)]),a=q[0],b=q[1]||a,c1=Math.min(a[0],b[0]),r1=Math.min(a[1],b[1]),c2=Math.max(a[0],b[0]),r2=Math.max(a[1],b[1]);
for(let r=r1;r<=r2;r++)for(let c=c1;c<=c2;c++)R.push(r*32+c);
return[1,c1,r1,c2,r2];
}
if(g[4]){
const w=g[4].toUpperCase();
if(w=="TRUE"||w=="FALSE")return[0,w=="TRUE"];
if(o()=="("){
i++;const a=[];
if(o()!=")"){a.push(x());while(o()==","){i++;a.push(x())}}
i++;return[4,w,a];
}
return[0,M];
}
if(g[5]=="("){const v=x();i++;return v}
return[0,0];
};
const un=()=>{
if("-+".includes(o()))return[2,t[i++][5],un()];
let a=pr();
for(;o()=="%";i++)a=[2,"%",a];
return a;
};
const x=()=>bin(()=>bin(()=>bin(()=>bin(()=>bin(un,["^"]),["*","/"]),["+","-"]),["&"]),["=","<>","<",">","<=",">="]);
return x();
}
function WB(text){
const cells={},order=[],Y=[];
for(const line of text.split("\n")){
if(!line)continue;
const[ref,s]=line.split("\t"),k=+ref.slice(1)*32+ref.charCodeAt(0)-64;
if(s[0]=="="){R=[];cells[k]={a:P(s.slice(1)),r:R};order.push([ref,k]);Y.push(k)}
else cells[k]={a:[0,s[0]=="'"?s.slice(1):({TRUE:!0,FALSE:!1}[s]??(/^-?\d+(\.\d+)?$/.test(s)?+s:s))]};
}
const CY=new Set(),EG={};
for(const k of Y)EG[k]=cells[k].r.filter(x=>cells[x]?.r);
for(const k of Y){
const s=new Set(),q=EG[k].slice();
while(q.length){const n=q.pop();if(n==k){CY.add(k);break}if(!s.has(n))q.push(...EG[n]),s.add(n);}
}
const memo={};
const get=k=>cells[k]?CY.has(k)?Q:k in memo?memo[k]:memo[k]=ev(cells[k].a):null;
const RC=n=>{let o=[];for(let r=n[2];r<=n[4];r++)for(let c=n[1];c<=n[3];)o.push(get(r*32+c++));return o}
const IT=(A,f)=>{for(const a of A)for(const v of a[0]==1?RC(a):[ev(a)]){const r=f(v,a[0]-1);if(r)return r}};
function FN(name,A){
switch(name){
case"SUM":case"AVERAGE":case"MIN":case"MAX":{
const ns=[];const r=IT(A,(v,w)=>{w&&(v=N(v));if(E(v))return v;typeof v=="number"&&ns.push(v)});if(r)return r;
if("SA".includes(name[0])){
let s=ns.reduce((p,q)=>p+q,0);
if(!isFinite(s))return U;
if(name[0]=="S")return s;
return ns.length?s/ns.length:H;
}
if(!ns.length)return 0;
return name=="MIN"?Math.min(...ns):Math.max(...ns);
}
case"COUNT":{
let n=0;
IT(A,(v,w)=>{if(E(v))return;if(w)n+=v==null?0:typeof v=="string"?!E(N(v)):1;else n+=typeof v=="number"});
return n;
}
case"IF":{
if(A.length<2||A.length>3)return V;
const c=B(ev(A[0]));if(E(c))return c;
if(c)return ev(A[1]);
return A.length==3?ev(A[2]):false;
}
case"CONCAT":{
let s="";const r=IT(A,v=>{if(E(v))return v;s+=T(v)});if(r)return r;return s;
}
case"LEFT":case"RIGHT":{
if(A.length<1||A.length>2)return V;
const v=ev(A[0]);if(E(v))return v;
const t=T(v);let n=1;
if(A.length==2){n=J(ev(A[1]));if(E(n))return n}
if(n<0)return V;
return name[0]=="L"?t.slice(0,n):n==0?"":t.slice(-n);
}
case"LEN":{
if(A.length!=1)return V;
const v=ev(A[0]);if(E(v))return v;
return T(v).length;
}
case"DATE":{
if(A.length!=3)return V;
const q=A.map(a=>J(ev(a)));
for(const n of q)if(E(n))return n;
const[y,mo,d]=q;
if(y<1900||y>9999)return U;
const s=Date.UTC(y,mo-1,d)/864e5+25569;
return s>=61&&s<=2958465?s:U;
}
case"YEAR":case"MONTH":case"DAY":{
if(A.length!=1)return V;
const x=N(ev(A[0]));if(E(x))return x;
const s=Math.floor(x);
if(s<61||s>2958465)return U;
const d=new Date((s-25569)*864e5);
return[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()]["YMD".indexOf(name[0])];
}
case"INDEX":{
if(A.length<2||A.length>3)return V;
const t=A[0];if(t[0]!=1)return V;
const w=t[3]-t[1]+1,h=t[4]-t[2]+1;
const n1=J(ev(A[1]));if(E(n1))return n1;
let r=n1,c=1;
if(A.length==2){if(h==1&&w>1)r=1,c=n1}
else if(E(c=J(ev(A[2]))))return c;
if(r<1||c<1)return V;
if(r>h||c>w)return F;
return get((t[2]+r-1)*32+t[1]+c-1);
}
case"MATCH":{
if(A.length<2||A.length>3)return V;
const v=ev(A[0]);if(E(v))return v;
if(v==null)return K;
const t=A[1];if(t[0]!=1)return V;
let ty=1;
if(A.length==3){const n=J(ev(A[2]));if(E(n))return n;ty=Math.sign(n)}
if(t[4]-t[2]>0&&t[3]-t[1]>0)return K;
const i=LK(RC(t),v,ty);
return i<0?K:i+1;
}
case"VLOOKUP":{
if(A.length<3||A.length>4)return V;
const v=ev(A[0]);if(E(v))return v;
if(v==null)return K;
const t=A[1];if(t[0]!=1)return V;
const cn=J(ev(A[2]));if(E(cn))return cn;
const ap=A.length==4?B(ev(A[3])):!0;if(E(ap))return ap;
if(cn<1)return V;
if(cn>t[3]-t[1]+1)return F;
const fc=[];for(let r=t[2];r<=t[4];r++)fc.push(get(r*32+t[1]));
const i=LK(fc,v,ap?1:0);
if(i<0)return K;
return get((t[2]+i)*32+t[1]+cn-1);
}
default:return M;
}
}
function ev(n){
const k=n[0];
if(!k)return n[1];
if(k==1)return n[1]==n[3]&&n[2]==n[4]?get(n[2]*32+n[1]):V;
if(k==2){
const a=ev(n[2]);if(E(a))return a;
if(n[1]=="+")return a;
const x=N(a);if(E(x))return x;
return n[1]=="%"?x/100:-x||0;
}
if(k==3){
const a=ev(n[2]),b=ev(n[3]);if(E(a))return a;if(E(b))return b;
const o=n[1];
if(o=="&")return T(a)+T(b);
if("=<><><=>=".includes(o)){const c=C(a,b);return c?c<0?o[0]=="<":o.includes(">"):o.includes("=")}
const x=N(a),y=N(b);if(E(x))return x;if(E(y))return y;
const r={"+":x+y,"-":x-y,"*":x*y,"/":x/y,"^":x**y}[o];
if(o=="/")return y==0?H:isFinite(r)?r:U;
if(o=="^"){if(x==0&&y==0)return U;if(x==0&&y<0)return H;if(r!=r)return U}
return isFinite(r)?r:U;
}
return FN(n[1],n[2]);
}
const fmt=v=>E(v)?v.e:v==null?0:typeof v=="number"?v+"":typeof v=="boolean"?v?"TRUE":"FALSE":JSON.stringify(v);
return order.map(([ref,k])=>`${ref}\t${fmt(get(k))}\n`).join("");
}
for(const id of b("/input").sort()){a("/output/"+id,{recursive:true});d("/output/"+id+"/values.txt",WB(c("/input/"+id+"/workbook.txt","utf8")));}
