"""Run under 'lake env python3' from formal-conjectures 9097e2f."""
import csv
import hashlib
import io
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from urllib.request import urlopen
from zipfile import ZipFile

here = Path(__file__).resolve().parent
cover = 'https://raw.githubusercontent.com/sturdy4days/open-math-agents/8923f0bad91fc76b8557b30c229c9824e120c9ea/research/Erdos1052/FactorCover/FactorCover.zip'
upstream = 'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/46e1b80f146b98befd9403bc06deb8445bc603aa/reductions/'
extra = ['Erdos1052.erdos_1052.R1.H2.R1.H1.R1',
         'Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1']
path = [str(Path(x).resolve()) for x in os.environ['LEAN_PATH'].split(os.pathsep) if x]
assert '4.33.1' in subprocess.check_output(['lean', '--version'], text=True)

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    data = urlopen(cover).read()
    assert hashlib.sha256(data).hexdigest() == '89b585701c7ae4be49120ac40d88b75872da02d34f52720f9291a218358a90d3'
    with ZipFile(io.BytesIO(data)) as archive:
        manifest = archive.read('FactorCover/source-manifest.tsv').decode().splitlines()
        sources = []
        for row in csv.DictReader(manifest,delimiter='\t'):
            if row['scope'] != 'cover':
                continue
            f = Path(row['module_path'])
            data = archive.read('FactorCover/src/'+str(f))
            assert hashlib.sha256(data).hexdigest() == row['sha256']
            (root/f).parent.mkdir(parents=True,exist_ok=True)
            (root/f).write_bytes(data)
            sources.append(f)
    for problem in extra:
        f=Path('OMAReductions/R_'+problem.replace('.','_')+'.lean')
        (root/f).write_bytes(urlopen(upstream+problem+'.lean').read())
        sources.append(f)
    for name in ['ExistingLedger.lean','Residues.lean','Weighted.lean']:
        shutil.copy2(here/name,root/name)
        sources.append(Path(name))
    env={**os.environ, 'LEAN_PATH':os.pathsep.join([str(root),*path])}
    for f in sources:
        print('Checking',f,flush=True)
        subprocess.run(['lean','-j1','-DElab.async=false','-o',str(f.with_suffix('.olean')),str(f)],
                       cwd=root,env=env,check=True)
    subprocess.run(['leanchecker','-v','Weighted'],cwd=root,env=env,check=True)
