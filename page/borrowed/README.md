# What the page reuses, and what was changed

| From | Licence | Where | What was changed |
|---|---|---|---|
| [JupyterLab](https://github.com/jupyterlab/jupyterlab), the notebook cell and its icons | BSD-3-Clause, `jupyterlab/LICENSE` | `jupyterlab/*.svg`, and the cell rules in `../page.css` | Its layout: bar, prompt, input, output under the input, tools at the top right. The prompt shows the verification state in place of an execution count. A long cell's output stays at the foot of the window while the cell is on screen |
| [CodeMirror 6](https://codemirror.net): view 6.44.3, state 6.7.6, language 6.13.1, commands 6.11.2, autocomplete 6.20.4, search 6.7.3, lint 6.9.8, legacy-modes 6.5.5 | MIT, `codemirror/LICENSE` | `codemirror/codemirror.js`, bundled from `codemirror/entry.js` with esbuild 0.28.2 | Used through its public extensions in `../editor.js`: the Rust mode extended with Verus keywords and the `property!` sections, green for verified text, folded proof blocks, Verus errors as lint marks |
| [KaTeX](https://github.com/KaTeX/KaTeX) 0.19.1 | MIT, `katex/LICENSE` | `katex/` as released | `../maths.js` parses the standard's plain characters as formulas, aligns rows at their equals signs, sets eight short rows as two columns, and shrinks a formula to its column |
| [VS Code](https://github.com/microsoft/vscode), its default themes and editor defaults | MIT | The `--tok-*`, `--bp*`, `--line-*`, `--guide`, `--widget*` and `--select` values in `../page.css`; the token classes in `../editor.js` | Token colours from `extensions/theme-defaults/themes/light_plus.json` and `dark_plus.json`, editor colours from `light_modern.json` and `dark_modern.json`. From the editor's defaults: the system code font (Menlo, Consolas, Droid Sans Mono), line height 1.5, line numbers, indent guides every four columns, bracket pairs in three colours by depth, a boxed current line, a wrapped line continued at its own indent. Ours: `requires`, `ensures`, `invariant`, `decreases` and the `property!` section names take the control-flow colour, and a clause's key takes the property-name colour |
| [Primer](https://github.com/primer/primitives), GitHub's colour tokens | MIT | `--diff-*` and `--agent` in `../page.css` | The removed and added line colours of a suggested change, and the purple GitHub gives to finished automated work, used here for agents. Added lines are blue, because green on this page means verified |
| [Dafny](https://github.com/dafny-lang/ide-vscode), its verification gutter | MIT | The strip rules at `.input::before` in `../page.css` | Its grammar and no code: a solid line is verified, a zigzag is being verified, red is rejected. Ours: a broken line means a trusted contract is involved, grey for the contract itself and green for an item verified modulo trusted contracts |
| [React Flow](https://github.com/xyflow/xyflow), `smoothstep-edge.ts` | MIT, `LICENSE-xyflow` | `rounded` in `../shapes.js` | Its rounded corner, applied to any list of points |

Studied, with no code taken: [marimo](https://github.com/marimo-team/marimo) and [Livebook](https://github.com/livebook-dev/livebook)
(marking dependents of an edited cell as stale; Livebook's tools that appear on the cell under the pointer), VS Code's notebook (keys, and
no state colour behind the code), [vscode-lean4](https://github.com/leanprover/vscode-lean4) and
[Alectryon](https://github.com/cpitclaudel/alectryon) (proof state to the right of the code on a wide window), F* and the Lean blueprint
(two greens for "checked" and "checked with everything beneath it"; here one green and a broken strip), GitHub's suggested-change block,
and Zed's agent panel (GPL, so looked at only).

The page colours and the serif of the standard's text started from an earlier essay reader by the same author and were moved cooler, with one green that means verified.
