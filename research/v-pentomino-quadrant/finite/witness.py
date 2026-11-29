"""Check concrete V-pentomino packings against all cells of the square."""
import json
from pathlib import Path
def check(side, tiles):
    occupied = set()
    for i,j,a,b in tiles:
        if not (0 <= i <= side-3 and 0 <= j <= side-3 and a in (0,1) and b in (0,1)):
            raise ValueError('invalid bounding box or orientation')
        shape = {(i+2*a,j+k) for k in range(3)} | {(i+k,j+2*b) for k in range(3)}
        if len(shape) != 5 or occupied & shape:
            raise ValueError('tile size or collision')
        occupied.update(shape)
    if len(tiles) != (side*side-12)//5:
        raise ValueError('claimed number of tiles')
    print(f'Side {side}: {len(tiles)} tiles, {side*side-len(occupied)} holes')
if __name__ == '__main__':
    for side, tiles in json.loads(Path(__file__).with_name('packings.json').read_text()).items():
        check(int(side), tiles)
