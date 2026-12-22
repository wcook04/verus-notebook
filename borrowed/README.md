# What the page reuses, and what was changed

| From | Licence | Where | What was changed |
|---|---|---|---|
| [JupyterLab](https://github.com/jupyterlab/jupyterlab), the notebook cell and its icons | BSD-3-Clause, `jupyterlab/LICENSE` | `jupyterlab/*.svg`, and the cell rules in `../page.css` | Its order: prompt, input, output under the input, tools at the top right. The prompt shows the verification state in place of an execution count, and a cell closes to one line with its name and a sentence. A long cell's output stays at the foot of the window while the cell is on screen |
| [CodeMirror 6](https://codemirror.net): view 6.44.3, state 6.7.6, language 6.13.1, commands 6.11.2, autocomplete 6.20.4, search 6.7.3, lint 6.9.8, legacy-modes 6.5.5 | MIT, `codemirror/LICENSE` | `codemirror/codemirror.js`, bundled from `codemirror/entry.js` with esbuild 0.28.2 | Used through its public extensions in `../editor.js`: the Rust mode extended with Verus keywords and the `property!` sections, green for verified text, folded proof blocks, Verus errors as lint marks |
| [KaTeX](https://github.com/KaTeX/KaTeX) 0.19.1 | MIT, `katex/LICENSE` | `katex/` as released | `../maths.js` parses the standard's plain characters as formulas, aligns rows at their equals signs, sets eight short rows as two columns, and shrinks a formula to its column |
| [VS Code](https://github.com/microsoft/vscode), its token classes and editor defaults | MIT | The token classes in `../editor.js`; the line rules in `../page.css` | Which tokens are told apart (control flow, declarations, types, calls, constants), indent guides every four columns, bracket pairs matched by depth, and a wrapped line continued at its own indent. The colours are the page's own: four quiet hues and no green, because green on this page means verified |
| [Primer](https://github.com/primer/primitives), GitHub's colour tokens | MIT | `--diff-*` in `../page.css` | The removed and added line colours of a suggested change. Added lines are blue, because green on this page means verified |
| [Dafny](https://github.com/dafny-lang/ide-vscode), its verification gutter | MIT | The strip rules at `.input::before` in `../page.css` | Its grammar and no code: a solid line is verified, a zigzag is being verified, red is rejected. Ours: a broken grey line is a contract taken on trust |

Studied, with no code taken: [marimo](https://github.com/marimo-team/marimo) and [Livebook](https://github.com/livebook-dev/livebook)
(marking dependents of an edited cell as stale; Livebook's tools that appear on the cell under the pointer), VS Code's notebook (keys, and
no state colour behind the code), [vscode-lean4](https://github.com/leanprover/vscode-lean4) and
[Alectryon](https://github.com/cpitclaudel/alectryon) (proof state to the right of the code on a wide window), F* and the Lean blueprint
(two greens for "checked" and "checked with everything beneath it"; here one green and a broken strip), GitHub's suggested-change block,
and Zed's agent panel (GPL, so looked at only).

The fonts are [STIX Two Text](https://github.com/stipub/stixfonts) for the standard's words, [Source Sans 3](https://github.com/adobe-fonts/source-sans) for the notebook's own and [Source Code Pro](https://github.com/adobe-fonts/source-code-pro) for code, all under the SIL Open Font License, with the licences in `../fonts`.

The idea of a phrase on the left with its explanation beside it is Genius's.
