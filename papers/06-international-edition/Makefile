# English international edition: ten volumes and the executive presentation.
#   make data      regenerate generated/*.tex from the repository registries (no Lean build)
#   make           build every PDF into pdf/ and write pdf/MANIFEST.json and pdf/SHA256SUMS
VOLS = vol01-invitation vol02-foundations vol03-operators vol04-geometry vol05-seven-problems \
       vol06-evidence vol07-human-ai vol08-school vol09-earth-ocean-moon vol10-funding
all: data $(addsuffix .pdf,$(VOLS)) presentation.pdf
	mkdir -p pdf
	for v in $(VOLS) presentation; do cp $$v.pdf pdf/; done
	python3 manifest.py
data:
	python3 gen_data.py > /dev/null
%.pdf: %.tex edition.sty generated/data.tex
	latexmk -pdf -interaction=nonstopmode -halt-on-error $<
presentation.pdf: presentation.tex generated/data.tex
	latexmk -pdf -interaction=nonstopmode -halt-on-error presentation.tex
clean:
	latexmk -C; rm -f *.nav *.snm *.vrb
.PHONY: all data clean
