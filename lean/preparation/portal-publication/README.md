# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Szemerédi’s conjecture on distinct distances from one point in general position

## Original statement

    For $a\in A$ let $D_A(a)=|\{\|x-a\|_2:x\in A,\ x\ne a\}|$. Must there be some $a\in A$ for which $D_A(a)\ge \lfloor n/2\rfloor$?

## Source or original work

    Endre Szemerédi’s stronger conjecture, recorded by Paul Erdős in 1975, page 101, equation (6).

## Definitions and assumptions

    $A$ is a finite set of distinct points in the Euclidean plane $\mathbb{R}^2$. No three distinct points of $A$ lie on one line. Write $n=|A|$. Assume $n\ge 1$.

## Source attribution

Authors: Endre Szemerédi

Location: Section 1, printed p. 101, the stronger assertion in equation (6). The pinned distance count is defined on printed p. 99.

Szemerédi proposed the bound and proved a weaker one-third bound, recorded by Erdős. The eight-point counterexample is credited to Heiko Harborth in the literature. The Formal Conjectures Authors give a complete Lean disproof.

Previous manuscript commit: `805447957ea24cb6fb8773b1fe287e4c2ae97980`

## 中文题名

塞迈雷迪关于一般位置平面点集单点不同距离数的猜想

## 中文题面

对 $a\in A$，令 $D_A(a)=|\{\|x-a\|_2:x\in A,\ x\ne a\}|$。是否总存在 $a\in A$，使得 $D_A(a)\ge \lfloor n/2\rfloor$？

## 中文假设

$A$ 是欧氏平面 $\mathbb{R}^2$ 中的有限点集。$A$ 中任意三个互异点都不共线。令 $n=|A|$。 假设 $n\ge 1$。

## 中文来源说明

恩德雷·塞迈雷迪提出的加强猜想，保罗·埃尔德什于 1975 年记载，第 101 页式（6）。

## Mathematical value

This fixes the positive pinned-distance assertion and the distinctness assumptions so that its failure can be verified against an explicit finite configuration.

## 中文价值说明

固定单点距离的正向命题和互异点条件，可依据一个具体有限构型验证其否证。
