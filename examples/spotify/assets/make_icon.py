"""Package the generated logo and authored UI icons for the desktop app.

Pillow is used only for icon sizing/format conversion. The logo artwork is the
unchanged imagegen output in spoltify-logo.png; normal builds use these assets.
"""
import base64
import json
from pathlib import Path
import re

from PIL import Image

HERE = Path(__file__).resolve().parent
with Image.open(HERE / 'spoltify-logo.png') as source:
    icon = source.convert('RGBA').resize((256, 256), Image.Resampling.LANCZOS)
icon.save(HERE / 'spoltify.png', optimize=True)
icon.save(HERE / 'spoltify.ico', sizes=[(n, n) for n in (16, 20, 24, 32, 40, 48, 64, 128, 256)])
logo = 'data:image/png;base64,' + base64.b64encode((HERE / 'spoltify.png').read_bytes()).decode('ascii')
icons = json.loads((HERE / 'ui-icons.json').read_text(encoding='utf8'))
variables, selectors = [], []
for name, body in icons.items():
    svg = '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 24 24" fill="none" stroke="black" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round">' + body.replace('currentColor', 'black') + '</svg>'
    url = 'data:image/svg+xml;base64,' + base64.b64encode(svg.encode()).decode()
    variables.append(f"--icon-{name}:url('{url}');")
    selectors.append(f'[data-icon="{name}"]{{--glyph:var(--icon-{name})}}')
assets = '\n:root{--spoltify-icon:url(\'' + logo + '\');' + ''.join(variables) + '}\n' + '\n'.join(selectors) + '\n'
shell_path = HERE.parent / 'shell.html'
shell = shell_path.read_text(encoding='utf8')
shell = re.sub(r'<link rel="icon"[^>]*>', '<link rel="icon" type="image/png" href="' + logo + '">', shell, count=1)
shell = re.sub(r"--spoltify-icon:url\('[^']*'\);?", '', shell)
start, end = '/* APP_ASSETS_START */', '/* APP_ASSETS_END */'
if start in shell:
    shell = re.sub(re.escape(start) + r'.*?' + re.escape(end), start + assets + end, shell, flags=re.S)
else:
    shell = shell.replace('</style>', start + assets + end + '\n</style>', 1)
shell_path.write_text(shell, encoding='utf8', newline='\n')
print(f'Packaged generated logo, Windows icon sizes, and {len(icons)} UI icons')
