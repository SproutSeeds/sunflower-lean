Direct logarithmic pricing for three-petal sunflower capacity
Cody Mitchell, 29 December 2026, version 1.0.1
Paper DOI https://doi.org/10.5281/zenodo.25736890
Lean archive https://doi.org/10.5281/zenodo.25736430

The paper and its source are licensed under Creative Commons Attribution 4.0.
https://creativecommons.org/licenses/by/4.0/
The totals.py utility is also available under Apache 2.0.

Use pdfLaTeX with Latin Modern, AMS, booktabs, microtype, fancyhdr,
xcolor, hyperref, geometry and graphicx. The table is included.
Run twice from this directory.

export SOURCE_DATE_EPOCH=1798502400
pdflatex -no-shell-escape -halt-on-error DirectPricing.tex
pdflatex -no-shell-escape -halt-on-error DirectPricing.tex

To regenerate and verify the table, use Python 3 and ReportLab.
Supply the root of the extracted Lean archive to check the data.

python3 totals.py /path/to/extracted-lean

Acknowledgment
I thank Rob Osterman for collaborating with me on the computational search for three-petal sunflowers. He brought Eric Naslund’s certificate to my attention and helped identify repricing as a promising direction. That led me to study the logarithmic costs in the December 28 certificate.

This edition adds the acknowledgment. The mathematics and Lean archive are unchanged.
