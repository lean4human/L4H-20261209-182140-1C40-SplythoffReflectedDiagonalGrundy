# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Splythoff Nim Sprague–Grundy values on reflected diagonals

## Original statement

    Let $G(x,y)$ be the Sprague–Grundy value of normal-play Splythoff Nim with pile sizes $x,y\in\mathbb{N}_0$, where $\mathbb{N}_0=\{0,1,2,\ldots\}$. For an offset $d\in\mathbb{N}_0$, take the diagonal $y=x+d$ together with its reflected segment $x+y=d$. Since the piles are interchangeable, use representatives with $x\le y$ and write $R_d=\{(x,y)\in\mathbb{N}_0^2\mid x\le y\ \land\ (y=x+d\ \lor\ x+y=d)\}$. For every $d,g\in\mathbb{N}_0$, does there exist a position $(x,y)\in R_d$ with $G(x,y)=g$?

## Source or original work

    Robbert Fokkink and Dan Rust, A Modification of Wythoff Nim, arXiv:1904.08339v2 (18 November 2019). §9, printed p. 17.

## Definitions and assumptions

    Either pile may be empty. A player may remove a positive number of counters from one pile or the same positive number from both piles. If equal removal empties the smaller pile and leaves counters in the larger pile, the player may split the remainder into two piles as part of the move. In ordered coordinates, write $m=\min(x,y)$ and $M=\max(x,y)$. The split clause allows a resulting pair $(u,v)$ with $m>0$ and $u+v=M-m$. A part of size zero represents the same unordered option as the double removal of $m$ counters from each pile. $G$ is the least nonnegative integer absent from the Sprague–Grundy values of the legal options, so $G(0,0)=0$.
