import { readFileSync, writeFileSync } from 'node:fs'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { resolve } from 'node:path'
import { marked } from 'marked'
import katex from 'katex'
import puppeteer from 'puppeteer-core'
import { PDFDocument } from 'pdf-lib'

process.chdir(fileURLToPath(new URL('.', import.meta.url)))
const { author } = JSON.parse(readFileSync('package.json', 'utf8'))
const css = `
@page {size: A4; margin: 19mm 19mm 21mm}
body {margin:0; color:#172635; font:10.7pt/1.47 Georgia,serif}
body:lang(ja) {font:10pt/1.62 "Hiragino Mincho ProN","Noto Serif CJK JP",serif; line-break:strict}
h1,h2,h3,strong,th,.caption {font-family:Arial,"Hiragino Sans","Noto Sans CJK JP",sans-serif;color:#163956}
h1 {margin:0 0 12pt; border-top:4pt solid #08776e; padding:14pt 0 0; font-size:23pt; line-height:1.2; text-wrap:balance}
h1:lang(ja) {font-size:20pt; line-height:1.39}
h2 {margin:16pt 0 6pt; font-size:15pt; border-bottom:1px solid #a5bfbe}
h3 {margin:12pt 0 5pt; font-size:12pt; color:#11685f}
p {text-wrap:pretty;margin:6pt 0; widows:2; orphans:2}
h1,h2,h3,p:has(+pre),p:has(+table),p:has(+.formula),p:has(+ul) {break-after:avoid}
body:lang(ja) h2:last-of-type, body:lang(en) h2:nth-last-of-type(2) {break-before:page}
h1 + p {margin:0 0 10pt; font:600 11pt Arial,sans-serif; color:#116f6a; break-after:avoid}
h1 + p + p {background:#f1f6f6; padding:10pt 12pt; font-size:96%}
ul {padding-left:17pt; margin:5pt 0}
li {margin:3pt 0}
a {color:#096860;text-decoration:none}
table {border-collapse:collapse;width:100%;font:9pt/1.36 Arial,"Hiragino Sans","Noto Sans CJK JP",sans-serif;font-variant-numeric:tabular-nums;margin:5pt 0 9pt}
th,td {padding:3.5pt 4pt;border-bottom:0.5pt solid #cddadb}
th {background:#e5efef;border-top:1pt solid #5c8389}
td[align=right] {white-space:nowrap}
tbody tr:nth-child(even) {background:#f6f8f9}
.caption,p:has(+table) {font-size:9pt;line-height:1.5}
figure,table,li,.formula,pre,.reference {break-inside:avoid}
figure {margin:8pt 0}
img {display:block;width:85%;margin:auto}
pre {background:#f1f6f6; padding:7pt; font:9pt/1.5 Menlo,monospace}
.katex {font-size:1.03em}
.katex-display {margin:8pt 0}
.reference {font-size:9.5pt; line-height:1.45; padding-left:1.7em; text-indent:-1.7em}
`

function render(md) {
  const equations = []
  // Hide math from the Markdown parser, including absolute values and subscripts.
  const src = md.replace(/\$\$([\s\S]+?)\$\$|\$([^$\n]+)\$/g, (_, block, inline) => {
    const tex = (block || inline).replace(/(\\tag\{\d+\})\s*(\\end\{aligned\})/, '$2 $1')
    const html = katex.renderToString(tex, {displayMode: !!block, strict: 'error'})
    return 'MATH' + (equations.push(html) - 1) + 'END'
  })
  return marked.parse(src).replace(/MATH(\d+)END/g, (_, i) => equations[i])
}

const executablePath = process.env.CHROME_PATH || (process.platform === 'darwin'
  ? '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome' : '/usr/bin/chromium')
const browser = await puppeteer.launch({executablePath, headless:true})
try {
  for (const lang of ['ja', 'en']) {
    const path = resolve(lang, 'main.md')
    const md = readFileSync(path, 'utf8')
    if (md.split('\n')[2] !== author) throw Error('Author mismatch in ' + path)
    const page = await browser.newPage()
    await page.setViewport({width:650,height:1000})
    await page.goto(pathToFileURL(path).href)
    await page.setContent('<!doctype html><html lang="'+lang+'"><meta charset="utf-8"><title>'+
      md.split('\n')[0].slice(2)+'</title><body>'+render(md)+'</body></html>')
    await page.addStyleTag({url:pathToFileURL(resolve('node_modules/katex/dist/katex.min.css')).href})
    await page.addStyleTag({content:css})
    const report = await page.evaluate(async () => {
      const all = selector => [...document.querySelectorAll(selector)]
      const title = document.querySelector('h1')
      const split = title.textContent.indexOf('最大分散比')
      if (split > 0) {
        const text = title.textContent
        title.replaceChildren(text.slice(0, split), document.createElement('br'), text.slice(split))
      }
      for (const img of all('img')) {
        await img.decode()
        const p = img.parentElement, caption = p.nextElementSibling
        const fig = document.createElement('figure')
        caption.className = 'caption'
        p.before(fig)
        fig.append(img,caption)
        p.remove()
      }
      for (const p of all('p')) if (/^\[\d+\]/.test(p.textContent)) p.className='reference'
      await document.fonts.ready
      for (const eq of all('.katex-display')) {
        eq.parentElement.className='formula'
        const math = eq.querySelector('.katex-html')
        const reserve = eq.querySelector('.tag') ? 62 : 0
        const width = math.querySelector('.base').getBoundingClientRect().width
        const ratio = (eq.clientWidth - reserve) / Math.max(width, math.scrollWidth)
        if (ratio<1) eq.style.fontSize = (ratio*.99)+'em'
      }
      if (document.body.scrollWidth>651) throw Error('Page content overflows')
      return [all('table').length, all('figure').length, all('.katex-display').length]
    })
    if (report.join() !== '10,1,22') throw Error('Unexpected counts '+report)
    const bytes = await page.pdf({format:'A4',preferCSSPageSize:true,
      printBackground:true,displayHeaderFooter:true,headerTemplate:'<span></span>',
      footerTemplate:'<div style="font:9px Arial;letter-spacing:1px;margin:0 19mm;color:#3f6775;width:100%">OPTIMAL RERANDOMIZATION &nbsp; / &nbsp; '+lang.toUpperCase()+'<span style="float:right" class="pageNumber"></span></div>'})
    const pdf = await PDFDocument.load(bytes, {updateMetadata: false})
    pdf.setAuthor(author)
    writeFileSync(resolve(lang, 'main.pdf'), await pdf.save())
    console.log(lang, report)
    await page.close()
  }
} finally {
  await browser.close()
}
