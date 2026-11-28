# Counters, registers, cellular automata and codes

Written proofs for the digital-logic and coding-theory conjectures in this repository. Theorem and lemma numbers are local to this file. Numerical checks are in `../scripts/verify.py`; Lean formalizations are in `../lean/`.

# Counters and carries

## The ruler table and Knuth’s merge-sort sequence

Let $t(1),t(2),\dots$ be the sequence obtained by writing, for $k=1,2,3,\dots$ in turn, the row $0,1,\dots,\nu(k)$:

$$
t=\underbrace{0}_{k=1},\ \underbrace{0,1}_{k=2},\ \underbrace{0}_{k=3},\ \underbrace{0,1,2}_{k=4},\
\underbrace{0}_{k=5},\ \underbrace{0,1}_{k=6},\ \underbrace{0}_{k=7},\ \underbrace{0,1,2,3}_{k=8},\ \dots
$$

This is Wechsler’s description of A215020, stated in that entry without proof. The entry itself defines A215020$(n)=\log_2$A182105$(n)$, and A182105 (“number of elements merged by bottom-up merge sort”) is pinned down by a construction of Knuth recorded in the entry: $e(1)=1$, and $e(n+1)=2e(n)$ if the value $e(n)$ has occurred an even number of times among $e(1),\dots,e(n)$, and $e(n+1)=1$ otherwise.

**Lemma 1.** For all $n\ge 1$, $e(n)=2^{t(n)}$. Hence A182105$=2^t$ and A215020$=t$.

*Proof.* Both sequences start with $1=2^{t(1)}$, and Knuth’s rule determines $e(n+1)$ from $e(1),\dots,e(n)$, so it suffices to show that $2^t$ obeys the rule. Let position $n$ hold the entry $j$ of row $k$, so $0\le j\le\nu(k)$. The value $j$ occurs in row $k'$ exactly when $j\le\nu(k')$, that is, when $2^j\mid k'$, and then once. Since $2^j\mid k$, the value $j$ occurs $k/2^j$ times among positions $1,\dots,n$ (the occurrence in row $k$ is at position $n$ itself). This number is even if and only if $2^{j+1}\mid k$, that is, if and only if $j<\nu(k)$, which is exactly when row $k$ continues with $j+1$. Otherwise row $k$ ends at position $n$ and row $k+1$ starts with $0$. This is Knuth’s rule written in exponents. ◻

The table has a recursive block structure, which drives everything in this section. Let $C_m$ be the concatenation of rows $1,\dots,2^m-1$ and let $P_m=C_m,(0,1,\dots,m)$, the concatenation of rows $1,\dots,2^m$. Because $\nu(2^{m-1}+j)=\nu(j)$ for $0<j<2^{m-1}$, rows $2^{m-1}+1,\dots,2^m-1$ repeat rows $1,\dots,2^{m-1}-1$, so $C_m=C_{m-1},(0,\dots,m-1),C_{m-1}$ and therefore

$$
\tag{E1}
P_0=(0),\qquad P_m=P_{m-1},\,P_{m-1},\,m\quad(m\ge 1).
$$

In particular $P_m$ has length $2^{m+1}-1$ and is the prefix of $t$ of that length. Since (E1) determines the words, any family of words satisfying it is $(P_m)$, and so consists of prefixes of $t$.

## The skew-binary counter (A215020)

In skew binary the digit at position $i$ has weight $w_i=2^{i+1}-1$, and the *canonical* form of a number uses digits $0,1,2$ with the rule that only the lowest nonzero digit may be $2$ (A169683). Skew binary is used for counters and random-access lists whose increment touches $O(1)$ digits [myers,okasaki]. The increment is:

- if the lowest nonzero digit is a $2$, at position $i$, replace it by $0$ and add $1$ at position $i+1$; the leftmost (most significant) changed position is $i+1$;

- otherwise add $1$ at position $0$; the changed position is $0$.

**Lemma 2.** Every $N\ge 0$ has exactly one canonical skew-binary form, and the increment maps the canonical form of $N$ to that of $N+1$.

*Proof.* *Increment.* Since $2w_i+1=w_{i+1}$, replacing a $2$ at $i$ by $0$ and adding $1$ at $i+1$ adds $1$ to the value. In the first case the digit at $i+1$ was $0$ or $1$ and becomes $1$ or $2$, and all lower digits are now $0$, so the form stays canonical. In the second case, the digit at $0$ becomes $2$ only if it was $1$, and then it is the lowest nonzero digit. So the increment maps canonical forms to canonical forms and adds $1$; starting from $0$ it produces a canonical form of every $N$.

*Uniqueness.* We claim that a canonical form whose highest nonzero digit is at position $h$ has value in $[w_h,2w_h]$. If the digit $d_h$ is $2$, all other digits are $0$ and the value is $2w_h$. If $d_h=1$, the rest is a canonical form of value at most $2w_{h-1}=w_h-1$ (by induction on $h$), so the value is at most $2w_h-1$. Since $2w_h=w_{h+1}-1$, the intervals $[w_h,2w_h]$ are disjoint, so the value determines $h$; it determines $d_h$ (equal to $2$ exactly when the value is $2w_h$); and induction on the rest finishes the proof. ◻

**Theorem 3.** For $n\ge 1$, the leftmost digit position that changes when the canonical skew-binary form of $n-1$ is incremented to that of $n$ equals $t(n)=$ A215020$(n)=\log_2$A182105$(n)$.

*Proof.* Let $S_m$ be the word of changed positions of the increments $0\to1\to\cdots\to w_m$; it has length $w_m=2^{m+1}-1$. We show that $S_m$ satisfies (E1). Clearly $S_0=(0)$. Let $m\ge 1$. The first $w_{m-1}$ increments give $S_{m-1}$ and reach $w_{m-1}$, whose form is a single $1$ at position $m-1$. For $0\le x<w_{m-1}$, the canonical form of $w_{m-1}+x$ is the $1$ at position $m-1$ followed by the form of $x$ (this is canonical and has the right value, so by Lemma 2 it is *the* form). Hence the increments from $w_{m-1}$ to $2w_{m-1}-1$ change the same positions as those from $0$ to $w_{m-1}-1$, namely the first $w_{m-1}-1$ entries of $S_{m-1}$. The next increment goes from $2w_{m-1}-1$ (digits $1,2$ at positions $m-1,m-2$; for $m=1$, the single digit $1$ at position $0$) to $2w_{m-1}$ (a single $2$ at position $m-1$); its leftmost change is at $m-1$, which is also the last entry of $S_{m-1}$. The final increment turns the $2$ at position $m-1$ into a $1$ at position $m$, which is the value $w_m$, and changes position $m$. So $S_m=S_{m-1},S_{m-1},m$, and $S_m=P_m$ for all $m$. ◻

Figure (see the paper PDF) shows the first fifteen increments.

## A Gray-code-like counter (A339451)

Wechsler’s sequence A339451 is a walk on the non-negative integers: $a(0)=0$, and at each step the walk toggles “the least significant bit that has never been toggled from the previous value”. Each value $h$ thus carries a counter $c(h)$, initially $0$: when the walk leaves $h$ it toggles bit $c(h)$ and then increments $c(h)$. (This is how the Maple program in the entry reads the definition.) Consecutive terms differ in exactly one bit, as in a Gray code. The entry (created by A. C. Wechsler, Dec 05 2020) says:

> “Conjectured connections: the position of the bit that is toggled to derive $a(n)$ from $a(n-1)$ is A215020$(n)$; the sequence of absolute differences of this sequence is A182105; there is some underlying connection to the ‘skew binary’ counting system.”

**Lemma 4.** Let $k\ge 0$ and let $h$ be a multiple of $2^k$. Suppose that at some moment the walk is at $h$ and $c(x)=0$ for every $x$ in the block $B=[h,h+2^k)$. Then during the next $2^{k+1}-2$ steps the walk stays in $B$, toggles the bits $F_k$, where

$$
F_0=(\ ),\qquad F_k=F_{k-1},\,k-1,\,F_{k-1},\,k-1,
$$

and ends at $h$ with $c(h)=k$.

*Proof.* Induction on $k$; for $k=0$ there is nothing to do. Let $k\ge1$ and split $B$ into the halves $L=[h,h+2^{k-1})$ and $U=[h',h'+2^{k-1})$ with $h'=h+2^{k-1}$. By induction the walk follows $F_{k-1}$ inside $L$ and returns to $h$ with $c(h)=k-1$. So it next toggles bit $k-1$, which is $0$ in $h$, and moves to $h'$. No value of $U$ has been left yet, so induction applies again: the walk follows $F_{k-1}$ inside $U$ and returns to $h'$ with $c(h')=k-1$. It then toggles bit $k-1$ of $h'$ and is back at $h$, with $c(h)=k$. The number of steps is $2(2^k-2)+2=2^{k+1}-2$. ◻

**Theorem 5.** For every $n\ge 1$ the bit toggled at step $n$ is $t(n)=$ A215020$(n)$, and $|a(n)-a(n-1)|=2^{t(n)}=$ A182105$(n)$. In particular the toggled bit at step $n$ equals the leftmost digit changed by the $n$-th skew-binary increment.

*Proof.* At time $0$ every value is fresh, so Lemma 4 with $h=0$ applies for every $k$: the toggle sequence starts with $F_k$ for every $k$. Put $G_k=F_k,k$. Then $G_0=(0)$ and $G_k=F_{k-1},k-1,F_{k-1},k-1,k=G_{k-1},G_{k-1},k$, which is (E1). So $G_k=P_k$, and $F_k$ is the prefix of $t$ of length $2^{k+1}-2$. As $k$ is arbitrary, the toggle sequence is $t$. Toggling bit $b$ changes the value by $\pm2^b$, and $2^t=$ A182105 by Lemma 1. The last claim is Theorem 3. ◻

The last sentence of Theorem 5 is our precise form of the “underlying connection to skew binary”. As a by-product, $a(2^{k+1}-2)=0$ and $a(2^{k+1}-1)=2^k$: the walk returns to $0$ after each completed excursion and then opens a new bit.

## A hiccup sequence (A045412)

Cloitre’s sequence A045412 is defined by $a(1)=3$ and, for $n>1$, $a(n)=a(n-1)+1$ if $n$ is already in the sequence and $a(n)=a(n-1)+3$ otherwise. C. J. Quines wrote in both A045412 and A182105 (Apr 07 2017): “It appears that A045412 gives the indices of the terms [of A182105] which are greater than $1$.”

**Theorem 6.** The set $Z=\{p\ge 1:$ A182105$(p)>1\}=\{p:t(p)>0\}$, listed in increasing order, is A045412.

*Proof.* The rule defining A045412 has exactly one solution: since the sequence increases and $a(1)=3$, we have $a(j)\ge j+2$, so whether $n$ is a term is decided by $a(1),\dots,a(n-2)$. Let $z_1<z_2<\cdots$ list $Z$. It is enough to show that $z_1=3$ and, for $n\ge 2$, $z_n-z_{n-1}=1$ if $t(n)>0$ and $=3$ if $t(n)=0$; then $z$ satisfies the same rule (with $n\in Z$ decided by earlier terms in the same way) and equals $a$.

Row $k$ of $t$ contributes to $Z$ its entries $1,\dots,\nu(k)$: nothing for odd $k$, and a run of $\nu(2m)=\nu(m)+1$ consecutive positions for $k=2m$. Call this run block $m$. Row $1$ is $(0)$ at position $1$ and row $2$ is $(0,1)$ at positions $2,3$, so $z_1=3$. Inside a block the gaps are $1$. From the last element of block $m-1$ (the end of row $2m-2$) to the first element of block $m$, the walk through $t$ skips row $2m-1$ (a single $0$) and the $0$ that starts row $2m$, so the gap is $3$. Thus the gap sequence is a concatenation, over $m=1,2,\dots$, of blocks $(3,1,\dots,1)$ of length $\nu(m)+1$ (with the first $3$ replaced by the start $z_1=3$). But $\nu(m)+1$ is also the length of row $m$ of $t$, and a row starts with $0$ followed by positive entries. So the index $n$ is the first index of a block exactly when position $n$ of $t$ is the first entry of a row, that is, when $t(n)=0$. ◻

## The add-without-carry loop (A050602)

The array A050602 is defined by $A(x,y)=0$ if $x\wedge y=0$ and $A(x,y)=1+A(x\oplus y,\,2(x\wedge y))$ otherwise. This is the classical loop that adds two numbers with only XOR, AND and shift (Figure (see the paper PDF)): $x\oplus y$ is the sum without carries, $2(x\wedge y)$ is the vector of carries, and $x+y$ is invariant. N. J. A. Sloane commented (Jun 21 2011): “Apparently the same as the following sequence. Infinite square array … where $T(m,n)$ = length of longest carry propagation when $u$ and $v$ are added in binary”. Following A192054, a carry is *generated* at position $i$ if $u_i=v_i=1$ and *propagated* if exactly one of $u_i,v_i$ is $1$. Write $g_i=u_iv_i$ and $p_i=u_i\oplus v_i$ (with $g_i=p_i=0$ for $i<0$); note that $g_i$ and $p_i$ are never both $1$. A *carry chain of length $L\ge1$ ending at $j$* is a run with $g_{j-L+1}=1$ and $p_{j-L+2}=\cdots=p_j=1$, and $T(u,v)$ is the largest such $L$ ($0$ if there is none). For example, $T(3,5)=3$.

The identity $A=T$ is folklore: it is the usual explanation of why the loop terminates quickly, and it is used informally in programming-contest editorials. We give a proof.

For $k\ge 1$ and a position $j$, let $C_k(j)=1$ if $g_{j-k}=1$ and $p_{j-k+1}=\cdots=p_{j-1}=1$, and $C_k(j)=0$ otherwise; so $C_k(j)=1$ means that a carry generated $k$ places below $j$ arrives at $j$, and equivalently that there is a carry chain of length $k$ ending at $j-1$.

**Lemma 7.** For each $j$ at most one $k\ge 1$ has $C_k(j)=1$.

*Proof.* If $C_k(j)=1$ then $p_{j-k}=0$ (because $g_{j-k}=1$) and $p_{j-k+1}=\dots=p_{j-1}=1$, so $j-k$ is the largest $i<j$ with $p_i=0$. This determines $k$. ◻

**Lemma 8.** Let $x_0=u$, $y_0=v$, $x_{k+1}=x_k\oplus y_k$ and $y_{k+1}=2(x_k\wedge y_k)$. For every $k\ge 1$ and every $j$, bit $j$ of $y_k$ is $C_k(j)$, and bit $j$ of $x_k$ is $p_j\oplus E_k(j)$, where $E_k(j)=\bigvee_{1\le l<k}C_l(j)$.

*Proof.* For $k=1$: bit $j$ of $y_1=2(u\wedge v)$ is $g_{j-1}=C_1(j)$, and $x_1=u\oplus v$ has bits $p_j$, while $E_1=0$. Assume the claim for $k$. Bit $0$ of $y_{k+1}$ is $0=C_{k+1}(0)$. For $j\ge0$, bit $j+1$ of $y_{k+1}$ is $(p_j\oplus E_k(j))\wedge C_k(j)$. If $C_k(j)=1$, then $E_k(j)=0$ by Lemma 7, and the bit is $p_j=C_k(j)\wedge p_j=C_{k+1}(j+1)$. If $C_k(j)=0$, the bit is $0$, and so is $C_{k+1}(j+1)=C_k(j)\wedge p_j$. Finally, bit $j$ of $x_{k+1}$ is $p_j\oplus E_k(j)\oplus C_k(j)$; since at most one of $C_1(j),\dots,C_k(j)$ is $1$, here $E_k(j)\oplus C_k(j)=E_k(j)\vee C_k(j)=E_{k+1}(j)$. ◻

**Theorem 9.** $A(u,v)=T(u,v)$ for all $u,v\ge 0$.

*Proof.* By Lemma 8, $y_{k}\ne0$ if and only if some carry chain of length exactly $k$ exists, and since the first $k$ positions of a longer chain form a chain of length $k$, this happens if and only if $T(u,v)\ge k$. Unwinding the recursion, $A(u,v)$ is the least $k\ge0$ with $x_k\wedge y_k=0$, that is, with $y_{k+1}=0$, that is, with $T(u,v)<k+1$. So $A(u,v)=T(u,v)$; in particular the recursion terminates. ◻

In hardware terms: the number of passes of the loop in Figure (see the paper PDF), and hence the latency of a self-timed adder built this way, is the length of the longest ripple chain.

**Remark 10.** We checked $A(u,v)=T(u,v)$ for all $u,v<512$, for $2\cdot10^5$ random pairs of $64$-bit numbers, and against the data of the entry.

# Registers over $\mathbb{F}_2$

## Zero-XOR sets (A359507, A359508, A359509)

> **Prior work.** A359507 and A359508 have earlier public Lean proofs in the Open Math Agents repository ([proofs/oeis-a359507.lean](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a359507.lean), [proofs/oeis-a359508.lean](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a359508.lean), credited to @agchua, 28 Nov 2026). The argument below was found independently and is given in full; the formula for A359509 has no earlier public proof that we know of.

P. Kagey defined (Jan 03 2023) A359506$(n)$ as the least $m$ such that some strictly increasing sequence $n=b_1<b_2<\cdots<b_t=m$ has $b_1\oplus\cdots\oplus b_t=0$, and A359507$(n)=$ A359506$(n)-n$. The entries A359507–A359509 contain:

- A359507: “Conjecture: $a(n)$ is of the form $2^k+1$ for all $n>0$.”

- A359508, $a(n)=\log_2(\text{A359507}(n)-1)$ with offset $1$: “Conjecture: $a(4k)=1$, $a(4k+1)=2$, $a(4k+2)=1$, $a(4k+3)=a(k)+2$ for $k>0$.”

- A359509, the number of subsets of $\{n,n+1,\dots,\text{A359506}(n)\}$ containing $n$ whose XOR is $0$: “Conjectured formula: $a(n)=2^{\text{A000295}(\text{A359508}(n))}$ for $n>0$,” where A000295$(k)=2^k-k-1$.

For a finite set $S$ of numbers, $\operatorname{span}(S)$ is the set of XORs of subsets of $S$ and $\operatorname{rank}S=\dim\operatorname{span}S$ over $\mathbb{F}_2$. Let $V_j=\{x:x<2^j\}$, a subspace of dimension $j$.

**Lemma 11.** 1.  For $n\ge1$, A359506$(n)=\min\{m>n:\ n\in\operatorname{span}\{n+1,\dots,m\}\}$.

2.  If $J$ is finite and $w\in\operatorname{span}J$, the number of $T\subseteq J$ with $\bigoplus T=w$ is $2^{|J|-\operatorname{rank}J}$.

3.  For $c\ge1$ and $j\ge0$, the aligned block $\{c2^j+r:0\le r<2^j\}$ spans $\langle c2^j\rangle\oplus V_j$ and has rank $j+1$.

*Proof.* (a) A sequence $n<b_2<\cdots<b_t=m$ with XOR $0$ says that $n=b_2\oplus\cdots\oplus b_t$, and $t\ge2$ because $n\ne0$. Conversely, if $n=\bigoplus T$ with $T\subseteq\{n+1,\dots,m\}$, then $T\ne\emptyset$ and sorting $\{n\}\cup T$ gives such a sequence ending at $\max T\le m$. (b) The map $T\mapsto\bigoplus T$ is $\mathbb{F}_2$-linear from $\mathbb{F}_2^J$ onto $\operatorname{span}J$; its kernel has dimension $|J|-\operatorname{rank}J$, and each fibre is a coset of the kernel. (c) The block contains $c2^j$ and the numbers $c2^j\oplus(c2^j+2^i)=2^i$ for $i<j$; every element is $c2^j\oplus r$ with $r\in V_j$; and $c2^j\notin V_j$. ◻

By (b), with $m=$ A359506$(n)$ and $J=\{n+1,\dots,m\}$, the sets counted by A359509$(n)$ are $\{n\}\cup T$ with $T\subseteq J$, $\bigoplus T=n$, so

$$
\tag{E2}
\text{A359509}(n)=2^{|J|-\operatorname{rank}J}.
$$

**Theorem 12.** Let $n\ge1$ and $s=\nu(n+1)$.

1.  If $n+1$ is not a power of $2$, then A359506$(n)=n+2^{s+1}+1$; put $k=s+1$.

2.  If $n=2^s-1$, then A359506$(n)=2^s+2^{s-1}$; put $k=s-1$.

In both cases A359507$(n)=2^k+1$, A359508$(n)=k$, the set $J=\{n+1,\dots,
\text{A359506}(n)\}$ has $|J|=2^k+1$ and $\operatorname{rank}J=k+2$, and therefore

$$
\text{A359509}(n)=2^{2^k+1-(k+2)}=2^{\text{A000295}(\text{A359508}(n))}.
$$

*Proof.* *Case A.* Write $n=Q2^{s+1}+2^s-1$; bit $s$ of $n$ is $0$, and $Q\ge1$ because $n+1$ is not a power of $2$. The set $J'=\{n+1,\dots,n+2^{s+1}\}$ is the union of the upper half $H=\{Q2^{s+1}+2^s+r:r<2^s\}$ of the block of $Q$ and the lower half $L=\{(Q+1)2^{s+1}+r:r<2^s\}$ of the block of $Q+1$. Let $m=n+2^{s+1}+1=(Q+1)2^{s+1}+2^s$.

*Existence.* The numbers $m$ and $m-1$ agree above bit $s$, and their low $s+1$ bits are $2^s$ and $2^s-1$; so $m\oplus(m-1)=2^{s+1}-1$, and $(n+1)\oplus m\oplus(m-1)=Q2^{s+1}+\bigl(2^s\oplus(2^{s+1}-1)
\bigr)=n$. Since $n+1$ and $m-1$ lie in $J'$, $n\in\operatorname{span}(J'\cup\{m\})$.

*Minimality.* We give a linear functional (a parity of some bits) that vanishes on $J'$ but not at $n$; then $n\notin\operatorname{span}J'$, and $n\notin\operatorname{span}\{n+1,\dots,m'\}$ for every $m'<m$. Let $f(x)=x_s+g(\lfloor x/2^{s+1}\rfloor)$, where $g$ is a parity of bits with $g(Q)=1$ and $g(Q+1)=0$: if $Q$ is odd take $g(y)=y_0$; if $Q$ is even, let $j=\nu(Q)\ge1$ and take $g(y)=y_0+y_j$ (adding $1$ to an even number changes only bit $0$, so $g(Q)=0+1$ and $g(Q+1)=1+1=0$). On $H$, $f=1+g(Q)=0$; on $L$, $f=0+g(Q+1)=0$; and $f(n)=0+g(Q)=1$. By Lemma 11(a), A359506$(n)=m$.

*Rank.* By Lemma 11(c), $\operatorname{span}H=\langle A\rangle+V_s$ and $\operatorname{span}L=\langle B\rangle+V_s$ with $A=(2Q+1)2^s$ and $B=(2Q+2)2^s$. The vectors $A$, $B$, $A\oplus B$ are nonzero with zero low $s$ bits, so none lies in $V_s$, and $\operatorname{rank}J'=s+2$. Also $m\notin\operatorname{span}J'$, since otherwise $n\in\operatorname{span}(J'\cup\{m\})=\operatorname{span}J'$. So $\operatorname{rank}J=s+3=k+2$ and $|J|=2^{s+1}+1=2^k+1$.

*Case B.* Here $n=2^s-1$ with $s\ge1$; let $m=2^s+2^{s-1}$ and $J'=\{2^s,\dots,m-1\}$, an aligned block ($c=2$, $j=s-1$) of rank $s$. Existence: $m\oplus(m-1)=2^{s-1}\oplus(2^{s-1}-1)=2^s-1=n$. Minimality: the functional $x\mapsto x_{s-1}$ vanishes on $J'$ and equals $1$ at $n$. Rank: as before $m\notin\operatorname{span}J'$, so $\operatorname{rank}J=s+1=k+2$, and $|J|=2^{s-1}+1=2^k+1$. The formula for A359509 now follows from (E2). ◻

For example, $n=11=1011_2$ is in case A with $s=2$, $Q=1$: A359506$(11)=20$, the witness is $11\oplus12\oplus19\oplus20=0$, the functional $x_2+x_3$ vanishes on $12,\dots,19$, and $J=\{12,\dots,20\}$ has $9$ elements and rank $5$, so A359509$(11)=2^4=16$.

**Corollary 13.** A359507$(n)$ is of the form $2^k+1$ for $n>0$, and A359508$(n)=\nu(n+1)+1$ unless $n=2^s-1$, when A359508$(n)=s-1$. Consequently, for $k>0$, A359508$(4k)=1$, A359508$(4k+1)=2$, A359508$(4k+2)=1$ and A359508$(4k+3)=$ A359508$(k)+2$.

*Proof.* The first two claims are Theorem 12. For $n=4k$ or $4k+2$ with $k>0$, $n+1$ is odd and larger than $1$, so the value is $0+1$. For $n=4k+1$, $n+1=2(2k+1)$ with $2k+1\ge3$, so the value is $1+1$. For $n=4k+3$, $\nu(n+1)=\nu(k+1)+2$, and $n+1$ is a power of $2$ exactly when $k+1$ is; in both cases the value exceeds A359508$(k)$ by $2$. ◻

**Remark 14.** The closed form for A359506 agrees with a computation from the definition for $1\le n<3\cdot10^5$, and the rank formula with the count (E2) for $n<2\cdot10^5$. Direct enumeration of subsets agrees with all data terms of A359509 with $|J|\le24$.

## Cycles of a linear feedback shift register (A337442)

A337442 (created by M. Schwartz, Aug 27 2020) counts the cycles of the Fibonacci linear feedback shift register whose taps are the binary digits of $n$. Following the program in the entry: let $m$ be the bit length of $n$; the state is $v\in\mathbb{F}_2^m$ (an $m$-bit number), and one clock maps

$$
L(v)=\bigl(2v\bmod 2^m\bigr)+\operatorname{parity}(v\wedge n),
$$

that is, the register shifts by one place and the new bit $0$ is the XOR of the tapped bits (Figure (see the paper PDF)a). $a(n)$ is the number of cycles of $L$ on all $2^m$ states. The entry states: “It appears that every term after $a(2)$ is even.”

**Lemma 15.** 1.  $L$ is an invertible linear map of $\mathbb{F}_2^m$.

2.  For $m\ge3$, every $M\in\mathrm{GL}(m,\mathbb{F}_2)$ acts on $\mathbb{F}_2^m$ as an even permutation.

*Proof.* (a) $L$ is linear because shifting and parity are. Bit $m-1$ of $n$ is $1$, so $v_{m-1}$ enters the new bit $0$. Given $w=L(v)$, bits $1,\dots,m-1$ of $w$ are $v_0,\dots,v_{m-2}$, and then $v_{m-1}=w_0\oplus
\bigoplus_{i<m-1,\,n_i=1}v_i$. (b) Over $\mathbb{F}_2$, Gaussian elimination writes every invertible matrix as a product of elementary matrices $I+E_{ij}$ with $i\ne j$ (no scaling is needed, and a row swap is a product of three row additions). The map $x\mapsto x+x_je_i$ fixes the $2^{m-1}$ vectors with $x_j=0$ and swaps $x$ with $x+e_i$ when $x_j=1$; so it is a product of $2^{m-2}$ transpositions, which is even for $m\ge3$. ◻

**Theorem 16.** $a(n)$ is even for every $n\ge3$.

*Proof.* A permutation of $N$ points with $c$ cycles has sign $(-1)^{N-c}$. For $n\ge4$ we have $m\ge3$, so by Lemma 15 the permutation $L$ of the $N=2^m$ states is even; hence $N-c$ is even, and so is $c=a(n)$. For $n=3$ the cycles are $\{00\}$ and $(01\to11\to10)$, so $a(3)=2$. ◻

The exception is genuine: for $n=2$ the register is the $2$-bit rotation, a single transposition, and $a(2)=3$.

**Remark 17.** The entry also states: “It appears that $a(2^n)$ is greater than each preceding term and is greater than or equal to each term up to $a(2^{n+1})$.” This follows from a published theorem. For $n=2^r$ the register is the pure cycling register on $r+1$ cells, so $a(2^r)=Z(r+1)$, the number of binary necklaces (A000031). Golomb conjectured, and Mykkeltveit proved [mykkeltveit], that no nonsingular feedback shift register of length $m$ has more cycles than the pure cycling register, so $a(k)\le Z(\text{bit length of }k)$. Hence $a(k)\le Z(r+1)=a(2^r)$ for $2^r\le k<2^{r+1}$, and $a(k)\le\max_{j\le r}Z(j)<Z(r+1)$ for $k<2^r$, because $Z$ is strictly increasing: $Z(1),\dots,Z(10)=
2,3,4,6,8,14,20,36,60,108$, and for $j\ge10$ the bounds $Z(j+1)\ge2^{j+1}/(j+1)$ and $Z(j)\le2^j/j+2^{j/2+1}$ give $Z(j+1)>Z(j)$. (The second claim is read with “up to” exclusive, as the data require.) We do not count this claim among our results.

**Remark 18.** The data agree, and no odd term occurs for $3\le n<2^{13}$.

## An XOR-and-rotate register (A337742)

> **Prior work.** The period-doubling identity has an earlier public Lean proof ([proofs/oeis-a337742.lean](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a337742.lean)). The divisibility by $3$ and by $n$ is, as far as we know, new.

A337742 (created by A. Yashin, Sep 17 2020) is the cycle length of the following register on $n$ bits. Two consecutive words $s_{t-1},s_t$ are kept; the next word is the bitwise XOR of the two, rotated by one place (Figure (see the paper PDF)b). It starts from $s_0=0$ and $s_1=$ a single $1$, and $a(n)$ is the period of the pair $(s_{t-1},s_t)$, as computed by the PARI program in the entry. The entry states: “It appears that $a(n)$ is divisible by $3$ and $n$.” It also conjectures $a(2n)=2a(n)$; that claim has a public formal proof in the Open Math Agents repository [oma] (file `proofs/oeis-a337742.lean`).

Identify an $n$-bit word with an element of $R_n=\mathbb{F}_2[x]/(x^n-1)$, bit $k$ being the coefficient of $x^k$; rotation by one place is multiplication by $x$. Then $s_{t+1}=x(s_t+s_{t-1})$, and with $M=\begin{pmatrix}0&1\\x&x\end{pmatrix}$ we have $(s_t,s_{t+1})^{\top}=M(s_{t-1},s_t)^{\top}$.

**Lemma 19.** $a(n)$ is the order of $M$ in $\mathrm{GL}_2(R_n)$.

*Proof.* The characteristic polynomial of $M$ is $\lambda^2+x\lambda+x$ (characteristic $2$), so $M^2=xM+xI$, and induction gives $M^t=s_tM+xs_{t-1}I$ for $t\ge1$. The pair returns to $(s_0,s_1)=(0,1)$ at time $T$ exactly when $s_T=0$ and $s_{T+1}=xs_{T-1}=1$, that is, when the entries $(1,2)$ and $(1,1)$ of $M^T$ are $0$ and $1$, that is, when $M^T=I$ (the other two entries are then forced by the formula). $M$ is invertible because $\det M=x$ is a unit. ◻

**Theorem 20.** For every $n\ge1$, $3\mid a(n)$ and $n\mid a(n)$. More precisely, if $n=2^en'$ with $n'$ odd, then $a(n')$ is odd and $a(n)=2^ea(n')$; in particular $a(2n)=2a(n)$.

*Proof.* *Divisibility by $3$.* The ring map $R_n\to\mathbb{F}_2$, $x\mapsto1$, sends $M$ to $\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)$, whose order is $3$.

*Divisibility by $n$.* If $M^T=I$ then $x^T=\det M^T=1$ in $R_n$. For $0<j<n$ the polynomial $x^j-1$ has degree less than $n$ and is nonzero, so $x$ has order exactly $n$ in $R_n^\times$, and $n\mid T$.

*The power of $2$.* Let $T_N$ denote the order of $M$ over $R_N$. The polynomial $x^{n'}-1$ is squarefree (its derivative is $x^{n'-1}$), so $R_{n'}$ is a product of finite fields of characteristic $2$. Over each such field, with $x\mapsto\xi\ne0$, the characteristic polynomial $\lambda^2+\xi\lambda+\xi$ has nonzero derivative $\xi$, so it has two distinct roots in a quadratic extension, both nonzero; $M$ is diagonalizable there, and its order divides the odd number $2^r-1$ of units of that extension. Hence $T_{n'}$, the least common multiple of these orders, is odd. Next, $x^n-1=(x^{n'}-1)^{2^e}$ over $\mathbb{F}_2$. Reducing modulo $x^{n'}-1$ shows $T_{n'}\mid T_n$, and $2^e\mid n\mid T_n$, so $2^eT_{n'}\mid T_n$. Conversely, over $R_n$ write $M^{T_{n'}}=I+N$, where every entry of $N$ is divisible by $x^{n'}-1$. Since $I$ and $N$ commute and $2=0$, $M^{2^eT_{n'}}=I+N^{2^e}=I$, because the entries of $N^{2^e}$ are divisible by $(x^{n'}-1)^{2^e}=x^n-1$. So $T_n=2^eT_{n'}$, and Lemma 19 finishes the proof. ◻

**Remark 21.** A direct simulation agrees with every data term below $3\cdot10^6$ ($n\le39$ except the largest terms), and $3\mid a(n)$, $n\mid a(n)$ and $a(n)=2^ea(n')$ with $a(n')$ odd hold for all $39$ data terms.

# Elementary cellular automata

## Conventions

An elementary cellular automaton (ECA) has cells $x(i)\in\{0,1\}$, $i\in\mathbb{Z}$, and replaces every cell by $R(x(i-1),x(i),x(i+1))$; in Wolfram’s numbering [wolfram] the output for the neighbourhood $(l,c,r)$ is bit $4l+2c+r$ of the rule number. We write neighbourhoods as strings $lcr$. Row $0$ is a single $1$ at $i=0$ on a background of $0$’s. The background itself evolves by $b\mapsto R(b,b,b)$; for Rules $47$ and $109$ it alternates $0,1,0,1,\dots$. The OEIS entries, all created by R. Price in January 2016, use the true infinite evolution and read row $n$ in the window $-n\le i\le n$: the “binary representation” is the window read as a decimal number, and the “number of ON cells” is the sum. We write $j=n-i$ for the place value of cell $i$ in row $n$, so the entry is $a(n)=\sum_{j=0}^{2n}x_n(n-j)B^j$ with $B=10$ (or $B=1$ for counts). Our simulation in these conventions reproduces every data term of the three entries. Figure (see the paper PDF) shows the first twelve rows.

**Center 22.** | $lcr$    | 111 | 110 | 101 | 100 | 011 | 010 | 001 | 000 |
|:---------|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|
| Rule 47  |  0  |  0  |  1  |  0  |  1  |  1  |  1  |  1  |
| Rule 109 |  0  |  1  |  1  |  0  |  1  |  1  |  0  |  1  |
| Rule 214 |  1  |  1  |  0  |  1  |  0  |  1  |  1  |  0  |

The method is the same for each rule: guess a formula for the whole infinite row $n$, check that one step of the rule maps the formula for row $n$ to the formula for row $n+1$ (a finite list of neighbourhoods), and read the requested number off the formula. The generating-function conjectures then reduce to the recurrences by the following standard fact.

**Lemma 23.** Let $D(x)=1-\sum_{k=1}^dd_kx^k$ and suppose $a(n)=\sum_{k=1}^dd_ka(n-k)$ for all $n\ge N\ge d$. Then $D(x)\sum_{n\ge0}a(n)x^n$ is the polynomial $\sum_{n<N}c_nx^n$ with $c_n=a(n)-\sum_{k=1}^{\min(n,d)}d_ka(n-k)$. Hence $\sum a(n)x^n=P(x)/D(x)$ for a polynomial $P$ of degree $<N$ if and only if $P=\sum_{n<N}c_nx^n$.

## Rule 214 (A267804)

> **Prior work.** An independent Lean proof was posted in Open Math Agents PR [#37855](https://github.com/lefttosolve2/open-math-agents/pull/37855) (28 Nov 2026). Ours is an independent, human-readable proof.

The entry contains: “Conjectures from Colin Barker, Jan 22 2016 and Apr 20 2019: $a(n)=10001a(n-2)-
10000a(n-4)$ for $n>3$. G.f.: $(1+111x+110x^2-10000x^3)/((1-x)(1+x)(1-100x)(1+100x))$.”

The background of Rule $214$ stays $0$. Let $f_n(j)=x_n(n-j)$ be the digit at place value $j$, with $f_n(j)=0$ for $j<0$ or $j>2n$. The cell at place value $j$ in row $n+1$ sees $(f_n(j),f_n(j-1),f_n(j-2))$ as $(l,c,r)$.

**Lemma 24.** For $0\le j\le2n$: $f_n(j)=1$ if $j\le2$; if $n$ is even and $j\ge3$, then $f_n(j)=0$ exactly when $j\equiv3\pmod4$; if $n$ is odd and $j\ge3$, then $f_n(j)=1$ exactly when $j\equiv1,2\pmod 4$. All cells outside the window are $0$.

*Proof.* Rows $0,1,2$ are $1$, $111$, $10111$. Let $n\ge2$ and write $j$ for a place value in row $n+1$. *$n$ even.* $j=0,1,2$ see $100,110,111\to1$. For $3\le j\le2n$, by $j\bmod4$: $3$: $011\to0$; $0$: $101\to0$; $1$: $110\to1$; $2$: $111\to1$. Then $j=2n+1\equiv1$ sees $010\to1$ and $j=2n+2\equiv2$ sees $001\to1$; outside, $000\to0$. This is the odd-row formula. *$n$ odd* ($n\ge3$). $j=0,1,2$ give $1$; $j=3$ sees $011\to0$ and $j=4$ sees $001\to1$. For $5\le j\le2n$, by $j\bmod 4$: $1$: $100\to1$; $2$: $110\to1$; $3$: $011\to0$; $0$: $001\to1$. Then $j=2n+1\equiv3$ sees $011\to0$ and $j=2n+2\equiv0$ sees $001\to1$. This is the even-row formula. ◻

**Theorem 25.** For all $n\ge0$, $a(n+2)=a(n)+10^{2n+1}c(n)$ with $c(n)=1011$ for even $n$ and $c(n)=1100$ for odd $n$. Consequently $a(n)=10001a(n-2)-10000a(n-4)$ for $n>3$, and the conjectured generating function holds.

*Proof.* By Lemma 24, $f_{n+2}(j)=f_n(j)$ for $j\le2n$, and the four new digits at $j=2n+1,\dots,2n+4$ are, from low to high, $1,1,0,1$ for even $n$ (residues $1,2,3,0$) and $0,0,1,1$ for odd $n$ (residues $3,0,1,2$); the case $n=0$ is checked directly. Then $a(n+4)-a(n+2)=10^{2n+5}c(n)=10^4(a(n+2)-a(n))$, which is the recurrence for $n+4\ge4$. Lemma 23 with $N=4$ gives the numerator $1,111,10111-10001,
1100111-10001\cdot111=1,111,110,-10000$. ◻

## Rule 109 (A267211)

> **Prior work.** An independent Lean proof was posted in Open Math Agents PR [#37936](https://github.com/lefttosolve2/open-math-agents/pull/37936) (28 Nov 2026). Ours is an independent, human-readable proof.

The entry contains: “Conjectures from Colin Barker, Jan 13 2016: $a(n)=a(n-3)+a(n-4)-a(n-7)$ for $n>7$. G.f.: $(1+x+5x^2+x^3+5x^4+x^5+3x^6-3x^7)/((1-x)^2(1+x)(1+x^2)(1+x+x^2))$.” Here $a(n)$ is the number of ON cells in the window of row $n$.

Rule $109$ is symmetric ($R(l,c,r)=R(r,c,l)$), and so is the seed, so $x_n(i)=x_n(-i)$ for all $n$; we describe the left half. Let $Q$ be the word of period $12$

$$
Q(0),\dots,Q(11)=0,0,1,0,1,0,1,1,1,1,1,0,
$$

that is, $Q(k)=1$ if and only if $k\bmod12\in\{2,4,6,7,8,9,10\}$.

**Lemma 26.** For all $n\ge2$ and $i\le0$: $x_n(i)=n\bmod2$ if $i<-n$ (background); $x_n(-n)=1-(n\bmod2)$; $x_n(-n+1)=1$; and $x_n(i)=Q\bigl((i+4n)\bmod12\bigr)$ for $-n+2\le i\le0$.

So, apart from two edge cells, the left half is a fixed periodic pattern moving $4$ cells to the left per step; this is visible in Figure (see the paper PDF).

*Proof.* Rows $2$ and $3$ are checked directly ($11111$ on $[-2,2]$; ON exactly at $\pm2$ and $|i|\ge4$). Let $n\ge3$, $b=n\bmod2$, and consider cell $i\le0$ of row $n+1$.

1.  $i<-n-1$: neighbourhood $bbb$, and $000\to1$, $111\to0$ give $1-b=(n+1)\bmod2$.

2.  $i=-n-1$: neighbourhood $(b,b,1-b)$: $001\to0$ or $110\to1$, that is, $b=1-((n+1)\bmod 2)$.

3.  $i=-n$: neighbourhood $(b,1-b,1)$, which is $011$ or $101$, both $\to1$.

4.  $i=-n+1$: neighbourhood $(1-b,1,Q(3n+2))$, with target $Q(3n+5)$. By $n\bmod4$ (which fixes $3n\bmod
    12$): $n\equiv0$: $111\to0=Q(5)$; $n\equiv1$: $010\to1=Q(8)$; $n\equiv2$: $111\to0=Q(11)$; $n\equiv3$: $010\to1=Q(2)$.

5.  $i=-n+2$: neighbourhood $(1,Q(3n+2),Q(3n+3))$, with target $Q(3n+6)$: $n\equiv0$: $110\to1=Q(6)$; $n\equiv1$: $101\to1=Q(9)$; $n\equiv2$: $111\to0=Q(0)$; $n\equiv3$: $100\to0=Q(3)$.

6.  $-n+3\le i\le-1$: with $k=i+4n$ the neighbourhood is $(Q(k-1),Q(k),Q(k+1))$ and the target is $Q(k+4)$. The identity $Q(k+4)=R_{109}(Q(k-1),Q(k),Q(k+1))$ holds for all twelve residues:

    **Center 27.** |                    |     |     |     |     |     |     |     |     |     |     |     |     |
    |:-------------------|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|
    | $k$                |  0  |  1  |  2  |  3  |  4  |  5  |  6  |  7  |  8  |  9  | 10  | 11  |
    | $Q(k-1)Q(k)Q(k+1)$ | 000 | 001 | 010 | 101 | 010 | 101 | 011 | 111 | 111 | 111 | 110 | 100 |
    | $R_{109}$          |  1  |  0  |  1  |  1  |  1  |  1  |  1  |  0  |  0  |  0  |  1  |  0  |
    | $Q(k+4)$           |  1  |  0  |  1  |  1  |  1  |  1  |  1  |  0  |  0  |  0  |  1  |  0  |

7.  $i=0$: by symmetry the right neighbour is $x_n(1)=x_n(-1)=Q(4n-1)$. Since $4n\bmod12\in\{0,4,8\}$ and $Q(11)=Q(1)$, $Q(3)=Q(5)$, $Q(7)=Q(9)$, this equals $Q(4n+1)$, and case (f) applies with $k=4n$.

 ◻

**Theorem 28.** For $n\ge2$, $a(n+4)=a(n)+E(n)$, where $E(n)=3,6,5$ for $n\equiv0,1,2\pmod3$. Consequently $a(n)=a(n-3)+a(n-4)-a(n-7)$ for $n>7$ (the bound is sharp), and the conjectured generating function holds.

*Proof.* Let $h_n(u)=x_n(u-n)$ be the cell at distance $u$ from the left end of the window. By symmetry $a(n)=2\sum_{u=0}^{n-1}h_n(u)+h_n(n)$, and by Lemma 26, $h_n(0)=1-(n\bmod2)$, $h_n(1)=1$ and $h_n(u)=Q(u+3n)$ for $2\le u\le n$. Replacing $n$ by $n+4$ shifts $u+3n$ by $12$, so $h_{n+4}(u)=h_n(u)$ for $u\le n$, and

$$
a(n+4)-a(n)=2\bigl[Q(4n)+Q(4n+1)+Q(4n+2)+Q(4n+3)\bigr]+Q(4n+4)-Q(4n),
$$

which depends only on $4n\bmod12$, that is, on $n\bmod3$; the three values are $2\cdot1+1-0=3$, $2\cdot3+1-1=6$ and $2\cdot3+0-1=5$. For $n\ge2$, $a(n+7)-a(n+3)=E(n+3)=E(n)=a(n+4)-a(n)$, which is the recurrence for $n+7\ge9$; for $n=8$ it reads $13=7+7-1$, and for $n=7$ it fails ($5\ne2+7-1$). The denominator of the generating function is $(1-x^3)(1-x^4)=1-x^3-x^4+x^7$, and Lemma 23 with $N=8$ and the data $1,1,5,2,7,7,10,5$ gives the numerator $1,1,5,1,5,1,3,-3$. ◻

As a by-product, $a(n+12)=a(n)+14$ for $n\ge2$.

**Remark 29.** The row formulas of Lemmas 24 and 26 agree with an exact simulation in every cell of the window for $n<150$ ($n<300$ for Rule $109$), and all conjectured formulas, recurrences and generating functions agree with the simulation for $n<150$.

# Codes

## Huffman codes for the weights $1,\dots,n$ (A126235, A126269)

> **Prior work.** Open Math Agents has only the formal statement of A126235 (PR [#2311](https://github.com/lefttosolve2/open-math-agents/pull/2311)); we found no earlier proof of either conjecture.

Huffman’s algorithm [huffman] keeps a multiset of weighted trees, initially the $n$ leaves; it repeatedly removes two trees of smallest weight and joins them under a new node whose weight is the sum. The codeword length of a symbol is the depth of its leaf. The OEIS does not fix a tie-breaking rule, so we allow any: a step may join any two trees $a,b$ with $w(a),w(b)\le w(c)$ for every other tree $c$. All our statements hold for every such run. Symbol $i$ has weight $i$.

- A126235 (offset 2; created by D. Hickerson, Dec 21 2006): $a(n)$ is the minimum codeword length. The entry states: “Conjecture: $a(n)=$ A099396$(n+1)=\lfloor\log_2(2(n+1)/3)\rfloor$. Equivalently, $a(n)=a(n-1)+1$ if $n$ has the form $3\cdot2^k-1$, $a(n)=a(n-1)$ otherwise. This is true at least for $n$ up to $1000$.”

- A126269 (offset 3; created by S. S. Dincer, Dec 22 2006): the numbers $k$ with $\mathrm{hcl}(k,k)<\mathrm{hcl}(k,k-1)$, where $\mathrm{hcl}(k,i)$ is the codeword length of symbol $i$. The entry states “Conjecture: $a(2k)=$ A033484$(k-1)$ and $a(2k-1)=$ A068156$(k-1)$, $k\ge2$”, that is, $a(2k)=3\cdot2^{k-1}-2$ and $a(2k-1)=3\cdot2^{k-1}-3$, and C. Barker conjectured (Aug 06 2019) the generating function $x^3(3+4x-2x^3)/((1-x)(1+x)(1-2x^2))$, the recurrence $a(n)=3a(n-2)-2a(n-4)$ for $n>6$, and an explicit formula.

Figure (see the paper PDF) shows the case $n=9$. The maximum codeword length (the sister sequence A126236) has a public formal proof [oma].

We use three standard facts about a multiset of weighted items and a full binary tree with these items as leaves, whose cost is $\sum w(\text{leaf})\,d(\text{leaf})$, $d$ denoting depth.

1.  *Huffman is optimal* [huffman], [clrs, Thm. 16.4]: every run, with any tie-breaking, produces a tree of minimum cost. If a run is stopped at some state $S$ (a multiset of trees), the rest of the run is a Huffman run on the items of $S$ (each tree of $S$ counting as one item of its weight), so the tree built on top of $S$ is optimal for those items.

2.  *Monotonicity*: in an optimal tree, $w(u)<w(v)$ implies $d(u)\ge d(v)$; otherwise exchanging $u$ and $v$ lowers the cost by $(w(v)-w(u))(d(u)-d(v))>0$.

3.  *Kraft*: in a full binary tree with $m\ge2$ leaves, $\sum2^{-d}=1$. So if all depths lie in $\{k,k+1\}$ and some leaf has depth $k$, then $k=\lfloor\log_2m\rfloor$, and there are $2^{k+1}-m\ge1$ leaves at depth $k$ and $2(m-2^k)$ at depth $k+1$.

Let $t=\lceil n/3\rceil-1$, so that $3t<n\le3t+3$.

**Lemma 30.** For $0\le s\le t$, the first $s$ merges are forced, whatever the tie-breaking, and the state after $s$ merges is: for $s=2j$, the leaves $3j+1,\dots,n$ and nodes of weights $3j+3,3j+6,\dots,6j$; for $s=2j+1$, the leaves $3j+3,\dots,n$ and nodes of weights $3j+3,3j+6,\dots,6j+3$.

*Proof.* Induction on $s$; the case $s=0$ is the initial state. Let $s<t$, so $3(s+1)\le3t<n$. If $s=2j$, the leaves $3j+1$ and $3j+2$ exist ($3j+2\le3(s+1)<n$) and are the two unique smallest items, because nodes weigh at least $3j+3$; joining them gives the node $6j+3=3(s+1)$. If $s=2j+1$, the smallest weight $3j+3$ is carried by exactly one leaf and one node (nodes have distinct weights), and every other item is heavier; so every tie-breaking rule joins these two, giving the node $6j+6=3(s+1)$. In both cases the new state is as stated. ◻

Let $R$ be the state after $t$ merges. Then:

1.  $R$ has $m=n-t=\lfloor2n/3\rfloor+1$ items.

2.  The two smallest items of $R$ are unique as items (the pair that the proof above would join next), and their weights add up to $3(t+1)\ge n$, with equality if and only if $3\mid n$.

3.  Leaf $n$ is the strict maximum of $R$ (nodes weigh at most $3t<n$), and leaf $n-1$ is an item of $R$.

4.  $R$ contains at most one leaf and at most one node of each weight; a node of weight $n-1$ can only be the node $3t$, when $n=3t+1$.

Since leaves $n$ and $n-1$ are items of $R$, their depths in the tree built on top of $R$ (the *$R$-tree*) are their codeword lengths.

**Lemma 31.** Let $L$ be a multiset of $m\ge2$ items with $x_1\le\dots\le x_m$ and $x_1+x_2>x_m$. Then in every optimal tree on $L$ all depths lie in $\{k,k+1\}$, $k=\lfloor\log_2m\rfloor$.

*Proof.* Suppose leaves $u,v$ have $d(v)\ge d(u)+2$. Let $a$ be the ancestor of $v$ at depth $d(u)+1$; it is an internal node, so its subtree has weight at least $x_1+x_2>x_m\ge w(u)$. Exchanging the subtree at $a$ with the leaf $u$ (they are disjoint) moves the subtree up one level and $u$ down one level, changing the cost by $w(u)-w(a)<0$, a contradiction. So depths differ by at most $1$, and (F3) gives $k$. ◻

**Lemma 32.** For every tie-breaking rule, the $R$-tree has all depths in $\{k,k+1\}$, where $k=\lfloor\log_2m\rfloor$.

*Proof.* If $3\nmid n$, Lemma 31 applies to $R$ by (b), (c) and (F1). Let $n=3q$, so $m=2q+1$, and the two smallest items $x_1,x_2$ of $R$ weigh $n$ in total. The next merge is forced by (b) and creates a node $a$ of weight $n$; let $L'$ be $R$ with $x_1,x_2$ replaced by $a$, so $|L'|=m-1=2q$. If $q=1$ ($n=3$), the claim is immediate. Otherwise the two smallest items of $L'$ are $x_3,x_4$, and $x_3+x_4>x_1+x_2=n$, because equality would force $x_1=x_2=x_3=x_4$, which (d) forbids. The largest items of $L'$ are leaf $n$ and $a$, both of weight $n$ and heavier than all others. By Lemma 31 and (F1) the tree on $L'$ has depths in $\{k',k'+1\}$ with $k'=\lfloor\log_2(2q)\rfloor$. If $2q$ is not a power of $2$, the number $2^{k'+1}-2q$ of items at depth $k'$ is even and positive, hence at least $2$; if leaf $n$ or $a$ had depth $k'+1$, then by (F2) all lighter items would too, leaving at most one item at depth $k'$. So both have depth $k'$ (also when $2q$ is a power of $2$, when all depths equal $k'$). In the $R$-tree, $x_1$ and $x_2$ then have depth $k'+1$ and all other items depth $k'$ or $k'+1$. Finally $m=2q+1$ is odd and at least $5$, so $\lfloor\log_2m\rfloor=\lfloor\log_2(2q)\rfloor=k'$. ◻

**Theorem 33.** For every $n\ge2$ and every tie-breaking rule, the minimum codeword length of a Huffman code for the weights $1,\dots,n$ is

$$
\lfloor\log_2(\lfloor2n/3\rfloor+1)\rfloor=\lfloor\log_2(2(n+1)/3)\rfloor,
$$

and it is the length of symbol $n$.

*Proof.* By Lemma 32 and (F3), at least one item of the $R$-tree has depth $k$. If leaf $n$, the strict maximum of $R$, had depth $k+1$, then by (F2) every item would have depth $k+1$, which is impossible. So symbol $n$ has length $k$, and by (F2) in the whole (optimal) tree every lighter symbol is at least as deep. For the second form, $\lfloor\log_2y\rfloor=\lfloor\log_2\lfloor y\rfloor\rfloor$ for $y\ge1$. If $3\nmid n$ then $\lfloor2(n+1)/3\rfloor=\lfloor2n/3\rfloor+1$. If $n=3q$ then $\lfloor2(n+1)/3\rfloor=2q$ while $\lfloor2n/3\rfloor+1=2q+1$, and $\lfloor\log_2(2q)\rfloor=\lfloor\log_2(2q+1)\rfloor$ because $2q+1\ge
3$ is odd and so not a power of $2$. ◻

The second form in the entry also follows: $a(n)$ increases exactly when $\lfloor2n/3\rfloor+1$ reaches a power of $2$, that is, at $n=3\cdot2^k-1$.

**Theorem 34.** For $n\ge2$ and every tie-breaking rule, $\mathrm{hcl}(n,n)<\mathrm{hcl}(n,n-1)$ if and only if $n\in\{3\cdot2^i-3,\ 3\cdot2^i-2:i\ge1\}$. Hence, with offset $3$, $a(2k-1)=3\cdot2^{k-1}-3=$ A068156$(k-1)$ and $a(2k)=3\cdot2^{k-1}-2=$ A033484$(k-1)$ for $k\ge2$, and Barker’s generating function, recurrence and explicit formula hold.

*Proof.* Symbol $n$ has length $k$ (Theorem 33), and leaf $n-1$ is an item of $R$ of depth $k$ or $k+1$; so $n$ is a term if and only if leaf $n-1$ has depth $k+1$. If $m=2^{k+1}-1$, then exactly one item has depth $k$, namely leaf $n$, so $n$ is a term. Otherwise $m\le2^{k+1}-2$ and at least two items have depth $k$. Suppose leaf $n-1$ had depth $k+1$. By (F2) all items lighter than $n-1$ have depth $k+1$, so the items of depth $k$ are among leaf $n$ and a possible node of weight $n-1$; there must be exactly two, so $2^{k+1}-m=2$ and $m$ is even. But by (d) that node exists only if $n=3t+1$, and then $m=2t+1$ is odd. So $n$ is not a term.

Thus $n$ is a term if and only if $\lfloor2n/3\rfloor=2^j-2$ for some $j\ge2$ (since $m\ge2$). With $M=2^{j-1}-1$ this reads $2M\le2n/3<2M+1$, that is, $n\in\{3M,3M+1\}=\{3\cdot2^i-3,3\cdot2^i-2\}$ with $i=j-1\ge1$. Listing these in increasing order gives the closed form; A068156$(j)=3\cdot2^j-3$ and A033484$(j)=3\cdot2^j-2$ for $j\ge1$. Each parity class $b_k=3\cdot2^k-c$ satisfies $b_{k+1}=3b_k-2b_{k-1}$, which is the recurrence for $n>6$; Lemma 23 with $D=1-3x^2+2x^4$ and the terms $3,4,9,10$ gives the numerator $3x^3+4x^4-2x^6$; and the explicit formula is the closed form written with $(-1)^n$. ◻

**Remark 35.** Heap-based Huffman with deterministic and random tie-breaking agrees with Theorems 33 and 34 for $2\le n\le3000$, and an enumeration of all tie-breaking branches for $n\le16$ gives a single depth vector for each $n$.

## Levenshtein distance to the reversal (A248336)

Let $\operatorname{lev}$ denote the Levenshtein (edit) distance [levenshtein,wagnerfischer]. A248336 (created by R. Zumkeller, Oct 05 2014) is the least $m$ with $\operatorname{lev}(m,\mathrm{rev}(m))=n$, where $\mathrm{rev}$ reverses the decimal digits and drops leading zeros (A004086). The entry lists the formula $a(2k)=10^{2k-1}+2(10^k-1)/9$, $a(2k+1)=10^{2k+1}$ (without proof), and C. Barker conjectured (Oct 07 2014) “$a(n)=111a(n-2)-1110a(n-4)+1000a(n-6)$ for $n>6$” and an empirical generating function. We prove the closed form, which implies both.

*Chains.* For strings $x,y$, a *chain* is a sequence of pairs $(i_1,j_1),\dots,(i_r,j_r)$, strictly increasing in both coordinates, with $x_{i_s}=y_{j_s}$. Add the sentinels $(0,0)$ and $(|x|+1,|y|+1)$. A gap between consecutive pairs leaves $a$ characters of $x$ and $b$ of $y$ unmatched and costs $\max(a,b)$ ($\min(a,b)$ substitutions and $|a-b|$ insertions or deletions), and no edit script does better on it. So $\operatorname{lev}(x,y)$ is the minimum over chains of the total gap cost. When $|x|=|y|=L$ this cost is $L-r+U$, where $U$ is the sum of the positive increments of the offset $j-i$ along the chain (which starts and ends at offset $0$); indeed $\max(a,b)=\frac{a+b}2+\frac{|a-b|}2$, the $a+b$ add up to $2(L-r)$, and the $|a-b|$ are the absolute offset changes, which add up to $2U$.

Throughout, $m$ has $L$ digits, $m=s\,0^t$ where $s$ has length $\ell=L-t\ge1$ and ends in a nonzero digit, so that $\mathrm{rev}(m)=\mathrm{rev}(s)$ has length $\ell$; we write $x=m$ and $y=\mathrm{rev}(s)$, so $y_i=s_{\ell+1-i}$.

**Lemma 36.** (a) $\operatorname{lev}(m,\mathrm{rev}\,m)\le L$. (b) If $t\ge1$, then $\operatorname{lev}\le L-1$. (c) If $L$ is odd, then $\operatorname{lev}\le L-1$.

*Proof.* Aligning $x_{o+i}$ with $y_i$ for $i=1,\dots,\ell$ at a fixed offset $o\in[0,t]$, and deleting the other $t$ characters of $x$, costs $t$ plus the number of mismatches, which is at most $L$; this proves (a). For (b) and (c) it suffices to find one match $x_{o+i}=y_i$ with $o\in[0,t]$, $1\le i\le\ell$. If $t\ge\ell-1$, take $o=\ell-1$, $i=1$: $x_\ell=s_\ell=y_1$. If $1\le t\le\ell-2$, take $o\in\{t,t-1\}$ with $o\equiv\ell+1\pmod2$ and $i=(\ell+1-o)/2$; then $1\le i$, $o+i=(\ell+1+o)/2\le\ell$ and $x_{o+i}=s_{\ell+1-i}=y_i$. This proves (b). If $t=0$ and $L$ is odd, the middle digit matches itself at offset $0$; together with (b) this proves (c). ◻

**Theorem 37.** $a(2k+1)=10^{2k+1}$ for $k\ge0$, and $a(2k)=10^{2k-1}+2(10^k-1)/9$, whose digits are $1\,0^{k-1}2^k$, for $k\ge1$. Consequently $a(n)=111a(n-2)-1110a(n-4)+1000a(n-6)$ for all $n>6$, and Barker’s empirical generating function $-2x(50x^5+50x^4-155x^3-55x^2+6x+5)/((x-1)(x+1)(10x-1)(10x+1)(10x^2-1))$ is correct.

*Proof.* *Odd $n=2k+1$.* By Lemma 36, a number with $L\le2k+1$ digits has $\operatorname{lev}\le2k$ (use (c) for odd $L$ and (a) for even $L$). So $a(n)\ge10^{2k+1}$, and $\operatorname{lev}(10^{2k+1},1)=2k+1$: the length difference is a lower bound and deleting the zeros attains it.

*Even $n=2k$: the value $A=1\,0^{k-1}2^k$ attains $2k$.* Here $\mathrm{rev}\,A=2^k0^{k-1}1$. The possible matches are: zeros $(i,j)$ with $2\le i\le k$, $k+1\le j\le2k-1$, and the pair $(1,2k)$, all of offset $\ge1$; and twos $(i,j)$ with $k+1\le i\le2k$, $1\le j\le k$, of offset $\le-1$. A chain cannot contain a match of each kind, since one coordinate would have to decrease. A chain of $r$ matches of the first kind ends at some $(i,j)$ with $i\le k$ and $j\ge k+r$, so its offset reaches $r$ and $U\ge r$. A chain of $r$ twos starts at some $(i,j)$ with $i\ge k+1$ and $j\le k-r+1$, so the offset drops to $-r$ and must come back to $0$: again $U\ge r$. So every chain costs $L-r+U\ge L=2k$, and with Lemma 36(a), $\operatorname{lev}=2k$.

*No smaller number attains $2k$.* Numbers with fewer than $2k$ digits have $\operatorname{lev}<2k$ by Lemma 36(a). Let $10^{2k-1}\le m<A$ with $\operatorname{lev}=2k$. By Lemma 36(b), $t=0$. The chain of all positions $i$ with $m_i=m_{2k+1-i}$ (offset $0$) costs $2k$ minus their number, so $m_i\ne m_{2k+1-i}$ for all $i$. Since $m<A<2\cdot10^{2k-1}$, $m_1=1$; and since $m<A$ and $A$ has zeros in positions $2,\dots,k$, so does $m$. Write $m=1\,0^{k-1}w$ with $|w|=k$. The digits of $w$ in positions $k+1,\dots,2k-1$ mirror zeros, so they are nonzero, and $m_{2k}\ne0$ because $t=0$. As $w<2^k$ (digitwise comparison) and all its digits are at least $1$, $w$ contains a digit $1$, at some position $k+q+1$ with $0\le q\le k-1$; its mirror is $y_{k-q}=1$. Then $(1,k-q),(2,k+1),(3,k+2),\dots,(k,2k-1)$ is a chain with $r=k$ and offsets $k-q-1\ge0$ followed by $k-1$, so $U=k-1$ and its cost is $2k-k+(k-1)=2k-1$, a contradiction. So $a(2k)=A$.

*Recurrence and generating function.* For $k\ge1$, $a(2k)=\frac1{10}100^k+\frac29 10^k-\frac29$ and, for $k\ge0$, $a(2k+1)=10\cdot100^k$. Since $(y-1)(y-10)(y-100)=y^3-111y^2+1110y-1000$, each parity class satisfies the recurrence as long as $n-6$ lies in the range of the closed form, that is, for all $n\ge7$. (It fails at $n=6$ because $a(0)=0$.) The denominator of the generating function equals $-(1-111x^2+1110x^4-1000x^6)$, and Lemma 23 with $N=7$ and the terms $0,10,12,1000,1022,100000,
100222$ gives the numerator $10x+12x^2-110x^3-310x^4+100x^5+100x^6$, which is Barker’s. ◻

**Remark 38.** A brute force over all $m<1.2\cdot10^8$ gives $a(0),\dots,a(8)$ in agreement with the entry.

## The next number at Hamming distance 4 (A182336)

> **Prior work.** An independent Lean proof was posted in Open Math Agents PR [#37381](https://github.com/lefttosolve2/open-math-agents/pull/37381) (28 Nov 2026). Ours is an independent, human-readable proof (also formalized here in `lean/OeisConjectures/A182336.lean`).

The Hamming distance [hamming] of two numbers is $D(n,m)=\operatorname{wt}(n\oplus m)$. A182336 (created by V. Shevelev, Apr 25 2012) is the least $m\ge n$ with $D(n,m)=4$. C. R. Greathouse IV conjectured (Apr 25 2012): “for $n>96$, $n+1\le a(n)\le9n/8+1$.”

**Theorem 39.** For every $n>96$, $n+1\le a(n)\le9n/8+1$. The threshold is sharp: $a(96)=111>9\cdot96/8+1$.

*Proof.* $a(n)\ne n$ because $D(n,n)=0$, so $a(n)\ge n+1$. For the upper bound it suffices to exhibit $m>n$ with $D(n,m)=4$ and $m\le9n/8+1$. Let $j\ge3$ be the lowest position $\ge3$ at which $n$ has a $0$ bit; so bits $3,\dots,j-1$ of $n$ are $1$. In each case below $m$ is $n$ with four bits toggled, one of them bit $j$ ($0\to1$) and the others below $j$; hence $m>n$ and $D(n,m)=4$. Let $\delta=m-n$.

- $j\ge6$: toggle bits $j,j-1,j-2,j-3$, so $\delta=2^j-2^{j-1}-2^{j-2}-2^{j-3}=2^{j-3}$. Since bits $3,\dots,j-1$ are $1$, $n\ge2^j-8$, so $n/8+1\ge2^{j-3}=\delta$.

- $j=5$: toggle bits $5,4,3,0$: $\delta=32-16-8\pm1\le9$.

- $j=4$: toggle bits $4,3,1,0$: $\delta\le16-8+2+1=11$.

- $j=3$: toggle bits $3,2,1,0$: with $b=n\bmod8$, $\delta=8+(7-b)-b=15-2b$.

Now let $n>96$, so $n/8+1>13$. The cases $j=4,5$ give $\delta\le11$. For $j=3$: if $n\ge112$ then $n/8+1\ge15\ge\delta$; if $97\le n\le111$, bit $3$ of $n$ being $0$ forces $n\le103$, so $b\ge1$ and $\delta\le13<n/8+1$. In all cases $a(n)\le n+\delta\le9n/8+1$. ◻

**Remark 40.** For $1\le n\le2\cdot10^5$ the bound fails for exactly $41$ values of $n$, the largest being $96$.

# A correction

## A bitonic sorter that does not sort (A381457)

A381457 (created by D. Clavijo, Mar 13 2025) encodes Batcher’s bitonic sorting network [batcher] in binary. The entry says: “This sequence extends the construction to arbitrary $n$ by padding to the next power of $2$ and pruning redundant comparators. The validity of this generalization as a sorting network remains conjectural; proofs are sought.”

As coded, the statement is false. The Python program in the entry (which reproduces the data; for instance $a(5)=22325$ has $15=3\cdot5$ bits) only emits the stages $(k,j)$ with $k\le n$; it does not pad to the next power of $2$. For $n=3$ it emits a single stage, $a(3)=5=101_2$. A stage consists of disjoint comparators, so on three wires it has at most one comparator, and some wire $w$ is never compared. That wire outputs its input value, and a $0$-$1$ input whose sorted order puts a different value on wire $w$ is not sorted (with the comparator $(0,1)$ of the stage $k=2$, $j=1$, the input $(1,1,0)$ stays unsorted). So the network encoded by $a(3)$ is not a sorting network. Batcher’s original (alternating-direction) bitonic sorter does not survive pruning either: padding to $N=2^K$ and deleting the comparators that touch the padded wires gives a network that fails the $0$-$1$ test for $n=3,5,6,7$ and $9\le n\le15$ (exhaustive check).

What is true is the following. Call a comparator network *standard* if every comparator $(i,j)$ with $i<j$ puts the minimum on wire $i$. The bitonic sorter has a standard form, in which the first stage of each merge compares wire $i$ with its mirror image in the block [clrs, Ch. 27].

**Proposition 41.** Let $S$ be a standard sorting network on $N$ wires and $n\le N$. Deleting from $S$ every comparator that touches a wire $\ge n$ gives a sorting network on $n$ wires.

*Proof.* Feed $S$ an input whose first $n$ values are arbitrary and whose wires $n,\dots,N-1$ carry $+\infty$. By induction over the comparators, the wires $\ge n$ always carry $+\infty$: a comparator $(i,j)$ with $j\ge n$ puts $\max(x_i,+\infty)=+\infty$ on $j$ and leaves $x_i$ on $i$, so it acts as the identity. Deleting these comparators therefore changes nothing on wires $0,\dots,n-1$, and $S$ sorts, so the outputs on wires $0,\dots,n-1$ are the $n$ finite inputs in increasing order. ◻

So the “pad and prune” construction is valid for every $n$ when it is applied to the standard form of the bitonic sorter (we also confirmed this by the $0$-$1$ test for $n\le16$), but the network that the entry encodes for $n=3$ is not a sorting network.

## References
- **[batcher]** K. E. Batcher, Sorting networks and their applications, in *Proceedings of the AFIPS Spring Joint Computer Conference*, Vol. 32, 1968, pp. 307–314.
- **[clrs]** T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*, 2nd edition, MIT Press, 2001.
- **[fine]** N. J. Fine, Binomial coefficients modulo a prime, *Amer. Math. Monthly* **54** (1947), 589–592.
- **[garg]** A. Garg, Proof of Conjecture 19 of Ballantine, Beck, Merca, and Sagan on elementary symmetric partitions, preprint, 2026, [arXiv:2606.09321](https://arxiv.org/abs/2606.09321).
- **[hamming]** R. W. Hamming, Error detecting and error correcting codes, *Bell System Tech. J.* **29** (1950), 147–160.
- **[huffman]** D. A. Huffman, A method for the construction of minimum-redundancy codes, *Proc. IRE* **40** (1952), 1098–1101.
- **[hjt]** H.-K. Hwang, S. Janson, and T.-H. Tsai, Identities and periodic oscillations of divide-and-conquer recurrences splitting at half, preprint, 2022, [arXiv:2210.10968](https://arxiv.org/abs/2210.10968).
- **[lean4]** L. de Moura and S. Ullrich, The Lean 4 theorem prover and programming language, in *Automated Deduction – CADE 28*, Lecture Notes in Comput. Sci., Vol. 12699, Springer, 2021, pp. 625–635.
- **[levenshtein]** V. I. Levenshtein, Binary codes capable of correcting deletions, insertions, and reversals, *Soviet Physics Doklady* **10** (1966), 707–710.
- **[mathlib]** The mathlib Community, The Lean mathematical library, in *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, ACM, 2020, pp. 367–381.
- **[myers]** E. W. Myers, An applicative random-access stack, *Inform. Process. Lett.* **17** (1983), 241–248.
- **[mykkeltveit]** J. Mykkeltveit, A proof of Golomb’s conjecture for the de Bruijn graph, *J. Combin. Theory Ser. B* **13** (1972), 40–45.
- **[oeis]** OEIS Foundation Inc., *The On-Line Encyclopedia of Integer Sequences*, <https://oeis.org>.
- **[okasaki]** C. Okasaki, *Purely Functional Data Structures*, Cambridge University Press, 1998.
- **[oma]** Open Math Agents, formal statements and proofs of OEIS conjectures in Lean, <https://github.com/lefttosolve2/open-math-agents>, files `proofs/oeis-a126236.lean` and `proofs/oeis-a337742.lean`.
- **[wagnerfischer]** R. A. Wagner and M. J. Fischer, The string-to-string correction problem, *J. ACM* **21** (1974), 168–173.
- **[wolfram]** S. Wolfram, *A New Kind of Science*, Wolfram Media, 2002.
