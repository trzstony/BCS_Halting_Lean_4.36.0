from pathlib import Path
import subprocess,re
root=Path.cwd()
formal=root/'prior/formal/.lake/packages/cslib-frontier'
out=formal/'.lake/build/lib/lean'
out.mkdir(exist_ok=True)
seen=set()
bases=[root/'checked-modules',root/'literal-tests/.joint-library',formal/'.lake/build/lib/lean',out]
def run(s):
 if s in seen or not s.startswith('CslibFrontier.'): return
 seen.add(s)
 p=s.replace('.','/')
 if any((b/(p+'.olean')).exists() for b in bases):return
 f=formal/(p+'.lean')
 for i in re.findall(r'^(?:public )?import (\S+)',f.read_text(),re.M):run(i)
 o=out/(p+'.olean');o.parent.mkdir(parents=True, exist_ok=True)
 print(s,flush=True)
 subprocess.run(['bash','-c','NATIVE_LEAN_OVERLAY="$PWD/native-code-producer/general-law" native-code-producer/lean-joint.sh --root="$4" -o "$2" "$3"', 'bash',str(out),str(o),str(f),str(formal)],check=True)
run('CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec')
