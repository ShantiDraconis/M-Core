# Build the papers, the book and the seven solution articles, and copy the PDFs to pdf/.
# Requires a TeX Live installation with latexmk (texlive-latex-extra, texlive-science).
PAPERS = 01-final-root/final-root 02-veritas/veritas 03-rh-criteria/rh-criteria 04-livro/livro

all: $(addsuffix .pdf,$(PAPERS))
	mkdir -p pdf
	cp 01-final-root/final-root.pdf pdf/01-final-root.pdf
	cp 02-veritas/veritas.pdf pdf/02-veritas.pdf
	cp 03-rh-criteria/rh-criteria.pdf pdf/03-rh-criteria.pdf
	cp 04-livro/livro.pdf pdf/04-livro.pdf
	$(MAKE) -C 05-solucoes all
	for a in 1-rh 2-pnp 3-ns 4-ym 5-bsd 6-hodge 7-beal; do cp 05-solucoes/$$a.pdf pdf/05-solucao-$$a.pdf; done

02-veritas/veritas.pdf: 02-veritas/and.tex 02-veritas/or.tex 02-veritas/cons.tex

04-livro/livro.pdf: $(wildcard 04-livro/cap/*.tex) $(wildcard 04-livro/gerado/rota-*.tex) 04-livro/gerado/apendice-declaracoes.tex 05-solucoes/gerado/proveniencia.tex

# Regenerates the route tables of the solution articles and of the book from pinned registry files:
#   make solucoes-tabelas PIN=<commit> MVEI=<clone of ShantiDraconis/mvei-formal-public>
#   with today's states from the statement map (only weakens a registry VERIFIED/CLOSED_MATH whose source changed):
#   make solucoes-tabelas PIN=8a92fc1 MVEI=<clone> STATE_PIN=<main commit>
solucoes-tabelas:
	cd 05-solucoes && $(if $(STATE_PIN),MCORE_ESTADOS=$(CURDIR)/mapa-enunciados/MAPA_ENUNCIADOS.json MCORE_STATE_PIN=$(STATE_PIN)) python3 gen_solucoes.py $(PIN) $(MVEI) && \
	  $(if $(STATE_PIN),MCORE_ESTADOS=$(CURDIR)/mapa-enunciados/MAPA_ENUNCIADOS.json MCORE_STATE_PIN=$(STATE_PIN)) python3 gen_secao2.py $(PIN)

# Regenera o Apêndice A do livro (precisa do lake build dos módulos em 04-livro/gerado/modulos.txt).
livro-axiomas:
	cd 04-livro && python3 gerado/gen_decls.py scan && python3 gerado/gen_decls.py run && python3 gerado/gen_decls.py tex

%.pdf: %.tex common/mcore-paper.sty common/refs.bib
	cd $(dir $<) && latexmk -pdf -interaction=nonstopmode -halt-on-error $(notdir $<)

tables:
	cd 02-veritas && python3 gen_tables.py

clean:
	for p in $(PAPERS); do (cd $$(dirname $$p) && latexmk -C); done
	$(MAKE) -C 05-solucoes clean

.PHONY: all clean tables livro-axiomas solucoes-tabelas
