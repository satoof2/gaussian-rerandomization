"""Render curves.csv as SVG using only the standard library."""
import csv
from pathlib import Path

root = Path(__file__).parent
with (root/"curves.csv").open() as f:
    rows = list(csv.DictReader(f))
with (root/"feasible.csv").open() as f:
    selected = list(csv.DictReader(f))
colors = {"ridge":"#ad4e12", "sum":"#843ca4", "joint":"#1675b0", "floor":"#03735f"}


def x(v):
    return 86 + (float(v)-.10)*2000


def y(loss):
    return 450 - (float(loss)-.32)*1050


svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="880" height="540" viewBox="0 0 880 540">',
       '<rect width="880" height="540" fill="white"/>',
       '<g font-family="sans-serif" font-size="14" fill="#183349">',
       '<text x="76" y="34" font-size="21">Loss at fixed acceptance probability  p = 0.01</text>',
       '<rect x="86" y="72" width="160" height="378" fill="#e2f4ea"/>',
       '<text x="100" y="96">V ≤ 0.18</text>',
       '<path d="M246 72V450" stroke="#436259" stroke-dasharray="5 4"/>',
       '<text x="55" y="64">L</text><text x="808" y="472">V</text>']
for i in range(7, 14):
    yy = y(i/20)
    svg.append(f'<path d="M86 {yy}h700" stroke="#dce3eb"/>'
               f'<text x="40" y="{yy+5}">{i/20:.2f}</text>')
for i in range(2, 10):
    svg.append(f'<text text-anchor="middle" x="{x(i/20)}" y="472">{i/20:.2f}</text>')
for i, (name, color) in enumerate(colors.items()):
    pts = " ".join(f'{x(r["V"]):.3f},{y(r["L"]):.3f}' for r in rows if r["method"] == name)
    label = ["Ridge", "Weighted sum", "Joint", "Floor"][i]
    svg.append(f'<polyline points="{pts}" fill="none" stroke="{color}" stroke-width="2.3"/>'
               f'<text x="{117+i*180}" y="512" fill="{color}" font-weight="bold">{label}</text>')
for r in selected:
    color = colors.get(r["method"], "#183349")
    svg.append(f'<circle cx="{x(r["V"])}" cy="{y(r["L"])}" r="4" fill="{color}" stroke="white"/>')
svg.append('</g></svg>')
(root/"curves.svg").write_text("\n".join(svg)+"\n")
