# Lattice walks, rectangles and resistor lattices

Written proofs for A022444, A022445, A121782, A355585 and A254460. Numerical checks are in `../scripts/`.

## Self-avoiding closed walks in the three-row strip (A022444, A022445)

> **Prior work.** Independent Lean proofs were posted in Open Math Agents PRs [#36615](https://github.com/lefttosolve2/open-math-agents/pull/36615) (A022445) and [#39559](https://github.com/lefttosolve2/open-math-agents/pull/39559) (A022444), both on 28 Nov 2026. Ours is an independent, human-readable proof.

**Statement.** Let a_r(n) be the number of self-avoiding closed walks of length 2n that start and end at (r,0) in the strip S = {0,1,2} x Z. "Self-avoiding" means no vertex is repeated except the start = end. Set a_r(0) = 1. Then

- A022445 (r = 0, boundary row): sum a_0(n) x^n = (1-4x+10x^2-14x^3+27x^4-18x^5+10x^6-6x^7) / ((1+x^2)^2 (1-2x)^2)
- A022444 (r = 1, middle row; data written with the strip as {-1,0,1}): sum a_1(n) x^n = (1-4x+14x^2-24x^3+37x^4-36x^5+16x^6-12x^7) / ((1+x^2)^2 (1-2x)^2)

Ralf Stephan conjectured both in 2004, and both are still marked "(conjectured)" on OEIS.

A by-product: the number of self-avoiding polygons in the strip, counted up to translation along Z, has g.f. sum p_n x^n = x^2 (2 - x + 3x^2) / ((1-2x)(1+x^2)), where 2n is the perimeter.

**Proof.**

*Step 1 (walks to polygons).* For n >= 2, a closed self-avoiding walk of length 2n from v traces a self-avoiding polygon (SAP) of perimeter 2n that has v as a vertex. Conversely, each such SAP gives exactly 2 walks, one per direction of travel. For n = 1 the only closed walks go out along an edge and straight back, which repeats that edge; they are not polygons, so a_r(1) = 0. Fix a SAP P up to translation along Z. Its translates that contain (r,0) as a vertex correspond one-to-one to the vertices of P on line r. Hence

  a_r(n) = [n=0] + 2 * sum over SAPs P of perimeter 2n (up to Z-translation) of V_r(P),

where V_r(P) is the number of vertices of P on line r.

*Step 2 (bijection with words).* By the Jordan curve theorem, a SAP is the boundary of a finite set of unit cells. Here those cells lie in two cell rows: row A between lines 0 and 1, and row B between lines 1 and 2. Read the cells column by column. Each column gives one letter: A, B, or D (= both cells). An empty column inside the range is impossible, because the vertical line there would split the interior. Two neighbouring columns cannot be {A},{B} or {B},{A}. Those two cells meet only at one corner, where the boundary would pass twice, so the polygon would not be simple. (Equivalently, the interior would be disconnected.) Conversely, take any nonempty word over {A,B,D} with no factor AB or BA. Its cells form a union of vertical intervals, with neighbouring intervals overlapping. That set is simply connected. It also has no pinch point, because the only possible pinch is a diagonal pair of cells, which needs adjacent columns {A},{B}. So its boundary is a simple closed lattice curve. This gives a bijection: SAPs in S up to Z-translation correspond to words in {A,B,D}^+ that avoid AB and BA.

*Step 3 (local statistics).* Write c_0 = c_{k+1} = empty set, and |A| = |B| = 1, |D| = 2.
- Every column is an interval, so it has exactly one top edge and one bottom edge. The vertical edges on the line between columns j and j+1 number |c_j Δ c_{j+1}|. So the perimeter is P(w) = sum_{i=1..k} 2 + sum_{j=0..k} |c_j Δ c_{j+1}|.
- A lattice point lies on the polygon exactly when the cells around it include at least one inside and at least one outside. Because there are no pinch points, each such point is visited exactly once. So V_0(w) = sum_{j=0..k} [A in c_j ∪ c_{j+1}]. Likewise V_1(w) = sum_{j=0..k} [the four cells around (j,1) are neither all inside nor all outside].

*Step 4 (transfer matrix).* Every statistic above is a sum over adjacent pairs of columns. So the generating function F(t,u,v) = sum_w t^{P(w)} u^{V_0(w)} v^{V_1(w)} equals s (I-M)^{-1} e, with states ordered A, B, D:

```
M = [[t^2 u v, 0,        t^3 u v],
     [0,       t^2 v,    t^3 u v],
     [t^3 u v, t^3 u v,  t^2 u  ]]
s = [t^3 u v, t^3 v, t^4 u v]   (left boundary + first column)
e = [t u v, t v, t^2 u v]^T     (right boundary)
```

By Step 1, the g.f. for a_0 is 1 + 2 (dF/du)|_{u=v=1, t^2=x}, and the g.f. for a_1 is 1 + 2 (dF/dv)|_{u=v=1, t^2=x}. Inverting the 3x3 matrix and differentiating is a finite symbolic computation. It gives exactly the two conjectured rational functions, and F(t,1,1) gives the polygon count p(x) above. QED.

Script: `scripts/a022444_a022445.py` (symbolic transfer-matrix computation, comparison with all OEIS terms, and a brute-force DFS for $n\le 9$).

## Summed squared radius of gyration of rectangles (A121782)

**Statement.** a(n) = n^2 (n-1) (n^2+2) / 3 (T. D. Noe, "appear"). Equivalently the g.f. is 2x^2(1+x)^2(4+x)/(1-x)^6 (Colin Barker, 2017), together with the order-6 recurrence.

**Definition used.** The OEIS name is terse. We read it in Jensen's usual normalisation: a(n) is the sum over all a x b rectangles with a + b = n (up to translation) of sum_{i<j} |r_i - r_j|^2, taken over the 2n lattice points on the boundary. (This equals N^2 p_N <R_g^2>_N.) This reading reproduces all 30 OEIS data terms exactly, which confirms it.

**Proof.** For N points, sum_{i<j} |r_i - r_j|^2 = N sum_i |r_i - c|^2, where c is the centroid. The boundary of an a x b rectangle has N = 2n points, and its centroid is (a/2, b/2). The x-deviations are:
- b+1 points at x = 0 and b+1 points at x = a, contributing (b+1) a^2/2 in total;
- 2 points at each x = 1..a-1, contributing 2 (a(a+1)(a+2)/12 - a^2/2), using sum_{x=0..a} (x - a/2)^2 = a(a+1)(a+2)/12.

So X(a,b) = a^2 (b-1)/2 + a(a+1)(a+2)/6, and the y-part is X(b,a). Summing, a(n) = 2n * sum_{a=1..n-1} (X(a,n-a) + X(n-a,a)) = 4n * sum_{a=1..n-1} X(a,n-a). This is a polynomial sum, and it equals n^2 (n-1) (n^2+2)/3. A degree-5 polynomial has a g.f. with denominator (1-x)^6, and expanding gives Barker's numerator. QED.

Script: `scripts/a121782.py`.

## The triangular resistor lattice (A355585)

Place a $1\,\Omega$ resistor on every edge of the infinite triangular lattice. In oblique coordinates the neighbours of the origin are $\pm(1,0)$, $\pm(0,1)$, $\pm(1,1)$. Let $R(j,k)$ be the resistance between the origin and $(j,k)$. Atkinson and van Steenwijk [AvS] showed that $R(j,k)=s/t+\frac{2\sqrt3}{\pi}\,u/v$ with $s/t,u/v\in\mathbb Q$. The OEIS stores $s,t,u,v$ as A355585–A355588, and A355585 contains the following conjecture.

**Conjecture 1.** , Conj. 1] Write $R(n,0)=s_n+\frac{2\sqrt3}{\pi}v_n$ with $s_n,v_n\in\mathbb Q$. Then $s_n-s_{n-1}=P_{n-1}(7)/3$ for $n\ge1$, where $P_k$ is the Legendre polynomial (so $P_k(7)=$A084768$(k)$).

Since $\pi$ is transcendental, $1$ and $\sqrt3/\pi$ are linearly independent over $\mathbb Q$, so $s_n$ and $v_n$ are uniquely determined by $R(n,0)$.

**Theorem 2.** For $n\ge1$,

$$
\tag{E1}
R(n,0)=\frac1\pi\int_{-1}^{1}\frac{U_{n-1}(u)^2}{\sqrt{4-u^2}}\,du,
$$

where $U_m$ is the Chebyshev polynomial of the second kind. Consequently

$$
s_n=\frac13\sum_{k=0}^{n-1}P_k(7),
$$

and the conjecture holds.

*Proof.* *Step 1 (Green’s function).* The standard lattice Green’s function representation [AvS,Cserti] is

$$
R(\mathbf r)=\frac1{4\pi^2}\iint_{[-\pi,\pi]^2}\frac{1-\cos(\mathbf k\cdot\mathbf r)}{3-\cos k_1-\cos k_2-\cos(k_1+k_2)}\,d\mathbf k .
$$

*Step 2 (the inner integral).* For $\mathbf r=(n,0)$ the numerator depends only on $k=k_1$. Since $\cos k_2+\cos(k+k_2)=2\cos(k/2)\cos(k_2+k/2)$, the denominator is $A-B\cos\theta$ with $A=3-\cos k$, $B=2\cos(k/2)$ and $\theta=k_2+k/2$. Using $\frac1{2\pi}\int_{-\pi}^{\pi}\frac{d\theta}{A-B\cos\theta}=(A^2-B^2)^{-1/2}$ and

$$
A^2-B^2=\cos^2k-8\cos k+7=(1-\cos k)(7-\cos k),
$$

we get

$$
R(n,0)=\frac1{2\pi}\int_{-\pi}^{\pi}\frac{1-\cos nk}{\sqrt{(1-\cos k)(7-\cos k)}}\,dk .
$$

*Step 3 (half angle).* Put $k=2\theta$. Then $1-\cos nk=2\sin^2 n\theta$, $1-\cos k=2\sin^2\theta$ and $7-\cos2\theta=2(4-\cos^2\theta)$. The integrand is even and invariant under $\theta\mapsto\pi-\theta$, so

$$
R(n,0)=\frac1\pi\int_0^\pi\frac{\sin^2 n\theta}{\sin\theta\,\sqrt{4-\cos^2\theta}}\,d\theta .
$$

Substitute $u=\cos\theta$. Since $\sin n\theta=\sin\theta\,U_{n-1}(\cos\theta)$ and $du=-\sin\theta\,d\theta$, this gives (E1). (For $n=1$ we get $\frac1\pi\cdot2\arcsin\frac12=\frac13$, the familiar nearest-neighbour value.)

*Step 4 (moments).* Let $J_m=\int_{-1}^1u^{2m}(4-u^2)^{-1/2}du$. Integrating by parts gives

$$
J_m=\frac{4(2m-1)}{2m}\,J_{m-1}-\frac{\sqrt3}{m},\qquad J_0=\frac\pi3 .
$$

Hence $J_m=q_m\pi+r_m\sqrt3$ with $q_m,r_m\in\mathbb Q$ and $q_m=\frac13\prod_{j=1}^m\frac{4(2j-1)}{2j}=\frac13\binom{2m}{m}$. Odd moments vanish. Therefore $R(n,0)=s_n+\frac{\sqrt3}{\pi}w_n$ with $w_n\in\mathbb Q$ and

$$
s_n=\tfrac13\,L\!\left(U_{n-1}^2\right),
$$

where $L$ is the linear functional on $\mathbb Q[u]$ given by $L(u^{2m})=\binom{2m}m$ and $L(u^{2m+1})=0$.

*Step 5.* Since $\binom{2m}{m}=\frac1\pi\int_0^\pi(2\cos\varphi)^{2m}d\varphi$, we have $L(f)=\frac1\pi\int_0^\pi f(2\cos\varphi)\,d\varphi$.

*Step 6 (telescoping).* $U_k(x)^2-U_{k-1}(x)^2=U_{2k}(x)$. To see this, put $x=\cos\theta$ and use $\sin^2(k+1)\theta-\sin^2k\theta=\sin(2k+1)\theta\,\sin\theta$. Since $U_{-1}=0$, $s_n=\frac13\sum_{k=0}^{n-1}L(U_{2k})$.

*Step 7 (Legendre).* Apply $L$ to $\sum_m U_m(x)t^m=(1-2xt+t^2)^{-1}$. Using $\frac1\pi\int_0^\pi\frac{d\varphi}{a-b\cos\varphi}=(a^2-b^2)^{-1/2}$ with $a=1+t^2$ and $b=4t$,

$$
\sum_{m\ge0}L(U_m)\,t^m=\frac1{\sqrt{(1+t^2)^2-16t^2}}=\frac1{\sqrt{1-14t^2+t^4}}
=\sum_{k\ge0}P_k(7)\,t^{2k},
$$

by the generating function of the Legendre polynomials. So $L(U_{2k})=P_k(7)$, which completes the proof. ◻

**Corollary 3.** The $\sqrt3$-coefficients are also explicit: $v_n=\frac12\sum_m c_{n,m}r_m$, where $U_{n-1}(u)^2=\sum_m c_{n,m}u^{2m}$ and the $r_m$ are as in Step 4. Moreover $\sum_{n\ge1}s_nz^n=\dfrac{z}{3(1-z)\sqrt{1-14z+z^2}}$, which is Mathar’s formula (43).

**Remark 4.** A finite form of Step 7, which avoids all analysis, is the identity

$$
\sum_{j=0}^{k}(-1)^j\binom{2k-j}{j}4^{k-j}\binom{2k-2j}{k-j}=P_k(7)=\sum_{i=0}^k\binom ki\binom{k+i}i3^i .
$$

This is the natural target for a Lean formalization. Electrically, $s_n$ is the integral (E1) taken over the full window $[-2,2]$ (divided by $3$) instead of $[-1,1]$.

**Verification.**

Using exact rational arithmetic for $n=1,\dots,11$, the values of $s_n$ and $v_n$ from the proof agree entry by entry with the column $k=0$ of A355585–A355588. For example, $s_{11}=52514317745/3$ and $v_{11}=-111125508824/7$. A direct numerical quadrature of the Atkinson–van Steenwijk integral agrees to 20 digits for $n\le8$.

## Lights Out on the king graph (A254460)

A254460$(n)$ counts the predecessors of the all-ones state of the automaton on the $n\times n$ king graph whose rule adds each cell to all its neighbours mod $2$. The entry states the “obvious conjecture” below.

**Theorem 5.** $a(n)=1$ if $n\equiv0,1\pmod3$, and $a(n)=2^{2n-1}$ if $n\equiv2\pmod 3$.

*Proof.* The king graph is the strong product $P_n\boxtimes P_n$, so its closed-neighbourhood matrix over $\mathbb{F}_2$ is $N\otimes N$. Here $N=N_n$ is the $n\times n$ tridiagonal matrix with all ones on the three diagonals, and $\operatorname{rank}(N\otimes N)=(\operatorname{rank}N)^2$. The determinants $d_n=\det N_n$ satisfy $d_n=d_{n-1}-d_{n-2}$ with $d_0=d_1=1$, so mod $2$ they are periodic with period $3$ and vanish exactly when $n\equiv2\pmod 3$. Deleting the first row and last column of $N_n$ leaves a unitriangular matrix, so $\operatorname{rank}N_n\ge n-1$. The all-ones vector $\mathbf 1$ lies in the column space of $N$, because $N$ is symmetric with unit diagonal (Sutner [Sutner]). Writing $N\mathbf x=\mathbf 1$, we get $(N\otimes N)(\mathbf x\otimes\mathbf x)=\mathbf 1\otimes\mathbf 1$, so the all-ones state has predecessors, and their number is $2^{\dim\ker}=2^{\,n^2-(\operatorname{rank}N)^2}$. This equals $1$ when $\operatorname{rank}N=n$, and $2^{n^2-(n-1)^2}=2^{2n-1}$ otherwise. ◻

## References
- **[AvS]** D. Atkinson and F. J. van Steenwijk, Infinite resistive lattices, *Amer. J. Phys.* **67** (1999), 486–492.
- **[Cserti]** J. Cserti, Application of the lattice Green’s function for calculating the resistance of an infinite network of resistors, *Amer. J. Phys.* **68** (2000), 896–906.
- **[Mathar]** R. J. Mathar, Recurrence for the Atkinson–Steenwijk integrals for resistors in the infinite triangular lattice, viXra:2208.0111, 2022.
- **[Sutner]** K. Sutner, Linear cellular automata and the Garden-of-Eden, *Math. Intelligencer* **11** (2) (1989).
- **[OEIS]** N. J. A. Sloane et al., The On-Line Encyclopedia of Integer Sequences, <https://oeis.org>.
