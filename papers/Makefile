# Build the three papers and copy the PDFs to pdf/.
# Requires a TeX Live installation with latexmk (texlive-latex-extra, texlive-science).
PAPERS = 01-final-root/final-root 02-veritas/veritas 03-rh-criteria/rh-criteria

all: $(addsuffix .pdf,$(PAPERS))
	mkdir -p pdf
	cp 01-final-root/final-root.pdf pdf/01-final-root.pdf
	cp 02-veritas/veritas.pdf pdf/02-veritas.pdf
	cp 03-rh-criteria/rh-criteria.pdf pdf/03-rh-criteria.pdf

02-veritas/veritas.pdf: 02-veritas/and.tex 02-veritas/or.tex 02-veritas/cons.tex

%.pdf: %.tex common/mcore-paper.sty common/refs.bib
	cd $(dir $<) && latexmk -pdf -interaction=nonstopmode -halt-on-error $(notdir $<)

tables:
	cd 02-veritas && python3 gen_tables.py

clean:
	for p in $(PAPERS); do (cd $$(dirname $$p) && latexmk -C); done

.PHONY: all clean tables
