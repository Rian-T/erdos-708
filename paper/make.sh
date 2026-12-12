#!/bin/sh
set -eu
cd "$(dirname "$0")"
sed 's/^## /\\newpage\n\n## /' Erdos708.md | pandoc -f markdown-auto_identifiers -t latex --template=template.tex -o Erdos708.tex
pdflatex -halt-on-error -interaction=nonstopmode Erdos708.tex
pdflatex -halt-on-error -interaction=nonstopmode Erdos708.tex
