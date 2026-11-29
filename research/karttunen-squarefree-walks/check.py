from pathlib import Path
import os, subprocess
from tempfile import TemporaryDirectory
root=Path(__file__).resolve().parent
env=dict(os.environ)
exe=root/'mona-bin/usr/bin/mona'
if not exe.exists():exe='mona'
else:env['LD_LIBRARY_PATH']=str(root/'mona-bin/usr/lib/x86_64-linux-gnu')
with TemporaryDirectory() as d:
 for j,c in enumerate((root/'checks.txt').read_text().splitlines()):
  if not c or c.startswith('#'):continue
  f=Path(d)/'query.mona'
  f.write_text((root/'definitions.mona').read_text()+c+'\n')
  r=subprocess.run([str(exe),'-q',str(f)],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
  print(c,'\n',r.stdout.strip(),flush=True)
  if r.returncode or 'Formula is valid' not in r.stdout:
   raise SystemExit(1)
