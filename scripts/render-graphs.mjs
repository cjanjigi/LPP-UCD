// Writes docs/graphs/<name>.md from docs/graphs/<name>.json.
// Usage: node scripts/render-graphs.mjs [--check]
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const directory = path.join(root, 'docs/graphs');
const site = 'https://cjanjigi.github.io/LPP-UCD/';

const statuses = {
  formalized: ['✓ Formalized', 'The statement is proved in Lean, and the comparator checks it.'],
  partial: ['◐ Formalized for $A_+$', 'The statement is proved in Lean, and the comparator checks it, for the step set $A_+=\\{0,e_1,\\dots,e_D\\}$ only.'],
  lemma: ['• Lean lemma', 'The Lean proof contains a result that plays this role. Its form can differ from the text.'],
  none: ['○ Not formalized', 'There is no Lean statement.'],
  assumption: ['Assumption', 'Assumed in the text.'],
  remark: ['Remark', 'A comment in the text.']
};

const nodeStyles = {
  formalized: 'stroke:#287255,stroke-width:3px',
  partial: 'stroke:#b48336,stroke-width:3px',
  none: 'stroke-dasharray:5 4',
  outside: 'stroke-dasharray:2 3'
};

/** GitHub reads $`...`$ as mathematics and leaves its contents alone. */
const githubMath = text => text.replace(/\$([^$`]+)\$/g, (_, tex) => '$`' + tex + '`$').replaceAll('|', '\\|');
const quote = text => text.replaceAll('&', '&amp;').replaceAll('"', '&quot;').replaceAll('<', '&lt;').replaceAll('>', '&gt;');

/** The line that declares `name`, so a link to a declaration that has moved or gone is an error. */
function declarationLine({ name, file }) {
  const pattern = new RegExp(`^(?:@\\[[^\\]]*\\] )?(?:private )?(?:theorem|lemma) ${name}(?![\\w.])`);
  const lines = fs.readFileSync(path.join(root, file), 'utf8').split('\n').flatMap((line, i) => pattern.test(line) ? [i + 1] : []);
  if (lines.length !== 1) throw new Error(`${file}: expected one declaration of ${name}, found ${lines.length}`);
  return lines[0];
}

function validate(graph) {
  const fail = message => { throw new Error(`${graph.slug}: ${message}`); };
  const results = new Map(graph.results.map(result => [result.id, result]));
  if (results.size !== graph.results.length) fail('duplicate result');
  const groups = new Set(graph.groups.map(group => group.id));
  const inputs = new Set(graph.external_inputs.map(input => input.id));
  for (const { id, group, lean } of graph.results) {
    if (!groups.has(group)) fail(`unknown group for ${id}`);
    if (!statuses[lean.status]) fail(`unknown Lean status for ${id}`);
    if (['formalized', 'partial', 'lemma'].includes(lean.status) !== lean.declarations.length > 0) fail(`status and declarations disagree for ${id}`);
  }
  for (const { from, to } of graph.edges) {
    if (!(results.has(from) || inputs.has(from)) || !results.has(to)) fail(`invalid edge ${from} -> ${to}`);
  }
  return results;
}

function overview(graph, results) {
  const node = new Map(graph.groups.map((group, i) => [group.id, `G${i}`]));
  const next = new Map(graph.groups.map(group => [group.id, new Set()]));
  for (const edge of graph.edges) {
    const from = results.get(edge.from)?.group, to = results.get(edge.to).group;
    if (from && from !== to) next.get(from).add(to);
  }
  const reaches = (from, to, seen = new Set()) => [...next.get(from)].some(step =>
    step === to || (!seen.has(step) && reaches(step, to, seen.add(step))));
  const lines = ['flowchart LR', ...graph.groups.map(group => `  ${node.get(group.id)}["${quote(group.title)}"]`)];
  for (const [from, targets] of next) for (const to of targets) {
    // Omit an arrow when a longer chain of arrows already joins the two groups.
    if (![...targets].some(step => step !== to && reaches(step, to))) lines.push(`  ${node.get(from)} --> ${node.get(to)}`);
  }
  return lines.join('\n');
}

/** The results of one group, and the results of other groups that they use. */
function detail(graph, results, group) {
  const inside = graph.results.filter(result => result.group === group.id);
  const edges = graph.edges.filter(edge => results.has(edge.from) && results.get(edge.to).group === group.id);
  const outside = [...new Set(edges.map(edge => edge.from))].map(id => results.get(id)).filter(result => result.group !== group.id);
  const node = new Map([...inside, ...outside].map((result, i) => [result.id, `R${i}`]));
  return ['flowchart TD',
    ...inside.map(result => `  ${node.get(result.id)}["<b>${result.label}</b><br/>${quote(result.title)}"]${nodeStyles[result.lean.status] ? `:::${result.lean.status}` : ''}`),
    ...outside.map(result => `  ${node.get(result.id)}(["${result.label}"]):::outside`),
    ...edges.map(edge => `  ${node.get(edge.from)} --> ${node.get(edge.to)}`),
    ...Object.entries(nodeStyles).filter(([name]) => name === 'outside' ? outside.length : inside.some(result => result.lean.status === name))
      .map(([name, style]) => `  classDef ${name} ${style}`)
  ].join('\n');
}

function leanCell({ status, scope, declarations }) {
  const links = declarations.map(item => `[\`${item.name}\`](../../${item.file}#L${declarationLine(item)})`).join(', ');
  // The label already names the step set, so the table does not repeat it.
  const note = scope.replace(/^For the step set .*?\$\./, '').trim();
  return [status === 'lemma' ? '' : statuses[status][0], links, note].filter(Boolean).join('<br>');
}

function render(graph) {
  const results = validate(graph);
  const used = Object.entries(statuses).filter(([status]) => graph.results.some(result => result.lean.status === status));
  const count = status => graph.results.filter(result => result.lean.status === status).length;
  return [
    `<!-- Generated from ${graph.slug}.json by scripts/render-graphs.mjs. -->`,
    `# Dependency graph: ${graph.short_title.toLowerCase()}`,
    `[${graph.title}](../../${graph.manuscript}) · [Interactive graph](${site}?graph=${graph.slug})`,
    'An arrow from A to B means that the written proof of B uses A.',
    '```mermaid\n' + overview(graph, results) + '\n```',
    '| Lean | Meaning | Results |\n| :--- | :--- | ---: |\n' +
      used.map(([status, [label, meaning]]) => `| ${githubMath(label)} | ${githubMath(meaning)} | ${count(status)} |`).join('\n'),
    ...graph.groups.flatMap(group => [
      `## ${group.title}`,
      group.summary,
      '```mermaid\n' + detail(graph, results, group) + '\n```',
      '| Result | | Page | Lean |\n| :--- | :--- | ---: | :--- |\n' + graph.results.filter(result => result.group === group.id).map(result =>
        `| **${result.label.replace(' ', '&nbsp;')}** | ${githubMath(result.title)} | ${result.page} | ${githubMath(leanCell(result.lean))} |`).join('\n')
    ])
  ].join('\n\n') + '\n';
}

const check = process.argv.includes('--check');
for (const name of fs.readdirSync(directory).filter(file => file.endsWith('.json')).sort()) {
  const graph = JSON.parse(fs.readFileSync(path.join(directory, name), 'utf8'));
  const target = path.join(directory, name.replace(/\.json$/, '.md'));
  const page = render(graph);
  if (!check) fs.writeFileSync(target, page);
  else if (!fs.existsSync(target) || fs.readFileSync(target, 'utf8') !== page) {
    console.error(`${path.relative(root, target)} is out of date. Run: node scripts/render-graphs.mjs`);
    process.exitCode = 1;
  }
}
