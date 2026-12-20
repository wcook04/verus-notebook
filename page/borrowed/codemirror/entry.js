// What the page takes from CodeMirror 6. Bundled with esbuild; the command and versions are in ../README.md.
export {EditorView, keymap, lineNumbers, highlightActiveLine, highlightActiveLineGutter, highlightSpecialChars, drawSelection, dropCursor, rectangularSelection, crosshairCursor, hoverTooltip, closeHoverTooltips, Decoration, WidgetType, placeholder, tooltips} from '@codemirror/view';
export {EditorState, EditorSelection, StateField, StateEffect, Annotation, Transaction, Prec, Compartment} from '@codemirror/state';
export {StreamLanguage, HighlightStyle, syntaxHighlighting, bracketMatching, matchBrackets, indentOnInput, indentUnit, codeFolding, foldGutter, foldService, foldEffect, unfoldEffect, foldedRanges, foldKeymap} from '@codemirror/language';
export {defaultKeymap, history, historyKeymap, indentWithTab, undo, undoDepth} from '@codemirror/commands';
export {autocompletion, closeBrackets, closeBracketsKeymap, completionKeymap, acceptCompletion, completionStatus} from '@codemirror/autocomplete';
export {highlightSelectionMatches, searchKeymap} from '@codemirror/search';
export {setDiagnostics, lintGutter, lintKeymap} from '@codemirror/lint';
export {simpleMode} from '@codemirror/legacy-modes/mode/simple-mode';
export {tags} from '@lezer/highlight';
