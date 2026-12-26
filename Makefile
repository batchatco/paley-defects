.PHONY: all local check
ENGINE = pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error -output-directory=tmp/pdfs paper/main.tex
IMAGE ?= docker.io/texlive/texlive:latest

all:
	mkdir -p tmp/pdfs
	podman run --rm --network=none --security-opt label=disable -v "$(CURDIR)":/work -w /work $(IMAGE) bash -c "$(ENGINE) && $(ENGINE)"

local:
	mkdir -p tmp/pdfs
	$(ENGINE)
	$(ENGINE)

check:
	cd lean && sha256sum --quiet -c SHA256SUMS
	python3 lean/check-grid.py
	python3 lean/check-adaptive.py
	python3 checks/local.py > checks/local.actual
	diff -u checks/local.txt checks/local.actual
	python3 checks/bounds.py > checks/bounds.actual
	diff -u checks/bounds.txt checks/bounds.actual
	python3 checks/extension.py > checks/extension.actual
	diff -u checks/extension.txt checks/extension.actual
	python3 checks/frame.py > checks/frame.actual
	diff -u checks/frame.txt checks/frame.actual
	rm checks/local.actual checks/bounds.actual checks/extension.actual checks/frame.actual
