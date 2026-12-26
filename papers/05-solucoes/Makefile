ARTS = 1-rh 2-pnp 3-ns 4-ym 5-bsd 6-hodge 7-beal
all: $(addsuffix .pdf,$(ARTS))
%.pdf: %.tex preamble.tex gerado/proveniencia.tex ../common/mcore-paper.sty ../common/refs.bib
	latexmk -pdf -interaction=nonstopmode -halt-on-error $<
clean:
	latexmk -C
.PHONY: all clean
