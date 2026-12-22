from pathlib import Path
import subprocess,re
root=Path.cwd()
formal=root/'prior/formal'
out=root/'native-code-producer/nonhyperlinear-overlay'
out.mkdir(exist_ok=True)
seen=set()
bases=[root/'checked-modules',root/'literal-tests/.joint-library',formal/'.lake/build/lib/lean',out]
def run(s):
 if s in seen or not s.startswith('Papers.'): return
 seen.add(s)
 p=s.replace('.','/')
 if any((b/(p+'.olean')).exists() for b in bases):return
 f=formal/(p+'.lean')
 for i in re.findall(r'^(?:public )?import (\S+)',f.read_text(),re.M):run(i)
 o=out/(p+'.olean');o.parent.mkdir(parents=True, exist_ok=True)
 print(s,flush=True)
 subprocess.run(['bash','-c','NATIVE_LEAN_OVERLAY="$1" native-code-producer/lean-joint.sh --root="$4" -o "$2" "$3"', 'bash',str(out),str(o),str(f),str(formal)],check=True)
for s in ['NonhyperlinearRowModel','NonhyperlinearSVValue','NonhyperlinearCommutingWire','NonhyperlinearSVGerms','NonhyperlinearCommutingValue']:
 run('Papers.LowTotalDegree.BCSHalting.'+s)
