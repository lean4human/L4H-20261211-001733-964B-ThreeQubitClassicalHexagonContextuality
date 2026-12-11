# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do classical hexagons capture every contextual line subgeometry on three qubits?

## Original statement

    Let $C$ be any set of lines of the three-qubit symplectic polar space $\mathcal W(5,2)$ with contextuality degree $d(C)>0$. Must there be a classically embedded split Cayley hexagon $H$ of order two and a binary assignment $f$ to the Pauli observables that attains $d(C)$ such that the lines violated by $f$ in $C$ are exactly the shared lines $C\cap H$? In particular, this would give $d(C)=|C\cap H|$.

## Source or original work

    Metod Saniga, Frédéric Holweck, Colm Kelleher, Axel Muller, Alain Giorgetti and Henri de Boutray, “Hexagons govern three-qubit contextuality,” Quantum 9 (2025), 1601. DOI 10.22331/q-2025-01-20-1601. Section 4.4, pp. 20–21 of arXiv:2312.07738v3, paragraph beginning “The message from the above-given observations”. See also the definitions in Sections 2 and 3.1.

## Definitions and assumptions

    Put $V=(\mathbb F_2^2)^3$. Identify a single-qubit pair $(0,0),(1,0),(0,1),(1,1)$ with $I,X,Z,Y=iXZ$, respectively, and let $P_v$ be the resulting tensor-product observable. The points are the nonzero $v\in V$. For $u=((a_j,b_j))_{j=1}^3$ and $v=((a'_j,b'_j))_{j=1}^3$, let $B(u,v)=\sum_{j=1}^3(a_jb'_j+b_ja'_j)$. A line is $\ell=\{u,v,u+v\}$ with distinct nonzero $u,v$ and $B(u,v)=0$.
    
    Let $s(\ell)\in\mathbb F_2$ be the Pauli sign bit, defined by $\prod_{q\in\ell}P_q=(-1)^{s(\ell)}I^{\otimes 3}$. For $f:V\to\mathbb F_2$, set
    $$
    U_C(f)=\left\{\ell\in C:\sum_{q\in\ell} f(q)\ne s(\ell)\right\},
    \qquad
    d(C)=\min_{f:V\to\mathbb F_2}|U_C(f)|.
    $$
    The zero label is on no line, so its assigned value does not affect the minimum. The notation $H$ refers to the line set of an embedded copy of the order-two split Cayley hexagon, with incidence as in equations (13)–(14) of the paper. For a classical embedding, at each point the three incident hexagon lines lie in a common totally isotropic plane, as described in Section 3.1.
