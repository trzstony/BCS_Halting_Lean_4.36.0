import os,pathlib,re,subprocess,sys
src=pathlib.Path(sys.argv[1])
overlay=pathlib.Path(sys.argv[2])
os.environ['LEAN_PATH']=str(overlay)+':'+os.environ['LEAN_PATH']
seen=set()
def scan(m):
 if m in seen or not m.startswith('CslibFrontier.'): return
 seen.add(m)
 rel=pathlib.Path(m.replace('.','/'))
 file=src/(str(rel)+'.lean')
 for n in re.findall(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)',file.read_text(),re.M):scan(n)
 dst=overlay/(str(rel)+'.olean')
 if not dst.exists():
  print('BUILD',m,flush=True)
  dst.parent.mkdir(parents=True,exist_ok=True)
  subprocess.run(['lean','-o',str(dst),str(file.relative_to(src))],cwd=src,check=True)
scan('CslibFrontier.Computability.PCP.Approximation.MaxExactThreeSAT')
print('Pinned MAX-E3SAT exports built.',flush=True)
