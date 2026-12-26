# The left edge of the triangular resistor array and its Hankel determinants

## Result and source convention

Start with a triangular grid of one-ohm resistors. Reduce it one row at a time by the star–triangle procedure of Emily Evans and Russell Jay Hendel, [*An Infinite 2-Dimensional Array Associated With Electric Circuits*](https://www.fq.math.ca/Papers1/60-5/evans.pdf), *The Fibonacci Quarterly* **60** (2022), 151–171. For each $s\ge1$ take the left edge of triangle $(2s-1,1)$ after $s$ reductions in a sufficiently large grid. Its resistance in ohms is $L_s$ in [equation (8.1)](https://www.fq.math.ca/Papers1/60-5/evans.pdf#page=12). This is a resistor value in the reduced network. It is distinct from a measurement between corners of the initial grid.

For $s\ge2$ write
$$
 L_s=\frac{n_s}{d_s}=\frac{n'_s}{2^{4s-7}},\qquad
 \gcd(n_s,d_s)=1,\qquad d_s>0,\qquad
 m_a=n'_{a+2}\quad(a\ge0).
$$
The normalized $n'_s$ are integers, as proved below. The first resistance $L_1=2/3$ is separate. The scaling above would give $n'_1=1/12$ and that value is unnecessary.

**Theorem.** For every positive integer $N$, a single initial grid with at least $8N-2$ rows suffices for all entries of the following identity. Each sampled value may also use its own grid with at least $4s-2$ rows at stage $s$.

$$
 \boxed{\displaystyle
 \det(m_{i+j})_{0\le i,j<N}=9^{N(N-1)/2}.}
 \tag{1}
$$
Neither the scaled numerators $m_a$ nor the actual resistances $L_{a+2}$ satisfy any eventual homogeneous linear recurrence with constant coefficients over any field of characteristic zero. We give an explicit finite bound on when any proposed recurrence must fail.

The main step is to recover all the sampled edge values from one series $W_0$ by
$$
 [x^a]W_0=16^a L_{a+1}\qquad(a\ge0). \tag{2}
$$
This reduces the question about evolving grids to a tridiagonal matrix with constant entries away from the first row.

**Indexing in [Conjecture 13.1 and Corollary 13.2, p. 167](https://www.fq.math.ca/Papers1/60-5/evans.pdf#page=17).** The exponent $T(j-1)$ in the paper is correct when $j$ is the matrix order, with $T(i)=i(i+1)/2$. The displayed indices run from $0$ through $j$ inclusive, giving order $j+1$ and hence exponent $T(j)$ instead. The last entry of the second row also lacks a prime. There is an unambiguous counterexample at $j=2$ even if that entry is interpreted literally, since $n_5=n'_5=2521$. Indeed
$$
 \det\begin{pmatrix}
 1&13&178\\13&178&2521\\178&2521&36526
 \end{pmatrix}=729,\qquad 9^{T(1)}=9.
$$
The leading two-by-two determinant equals $9$. We therefore give the formula by order, a counterexample to the printed dimensions, and the unconditional nonrecurrence conclusion. The normalized and reduced numerators must be distinguished. For instance $n'_4=178$, whereas $n_4=89$.

## 1. Reduction in a strip

Index an upright triangle by $(h,i)$ with $1\le i\le h$. Its vertices are $(h-1,i-1),(h,i-1),(h,i)$ in row and diagonal coordinates. Work first with a strip extending indefinitely away from the left boundary. At stage $s$ use $A_i$ for the left resistance in diagonal $i$ and $B_i$ for the common right and bottom resistance. Initially $A_i=B_i=1$ for all $i$. All values stay positive.

For clarity, a triangle with edges $(A_i,B_i,B_i)$ becomes a star with arms
$$
 u_i=\frac{A_iB_i}{A_i+2B_i},\qquad
 v_i=\frac{B_i^2}{A_i+2B_i}.
$$
The two arms at the endpoints of its left edge have value $u_i$ and the remaining arm has value $v_i$. At a common interior vertex the three arms are $(u_{i+1},u_{i+1},v_i)$. The inverse star transformation joins arms $a,b$ with an edge of value $a+b+ab/c$ if the third arm is $c$. At the left boundary two equal arms join in series. The new values are therefore
$$
 A'_1=2u_1,\qquad
 A'_{i+1}=2u_{i+1}+u_{i+1}^2/v_i,\qquad
 B'_i=u_{i+1}+2v_i\quad(i\ge1).
 \tag{3}
$$
In particular $A_i=B_i=1$ whenever $i>s$, by induction. For the right-edge orientation see also [Evans and Hendel, *Resistance values under transformations in regular triangular grids*, Figure 8](https://arxiv.org/pdf/2207.11207#page=10).

Here is the connection to finite grids. The reduced triangle $(h,i)$ has vertices at the old centers $(h,i),(h+1,i),(h+1,i+1)$. The third old center for each of its left, right and base edges is respectively $(h,i-1)$, $(h,i+1)$ and $(h+2,i+1)$ when present. The first is absent on the left boundary. The triples give (3), with the same value $B'_i$ for the right and base edges. In a grid initially of size $n$, after $s$ reductions, every triangle with
$$
 h-i\ge s,\qquad n-s-h\ge s
$$
has all three strip values. For $s=0$ this is the initial grid. At each step all the listed old centers have both corresponding margins at least $s-1$, so induction proves the assertion. For the left edge alone both new margins need only be at least $s-1$ when $s\ge1$, since its old centers do not decrease either margin. In particular $n\ge4s-2$ suffices at $(2s-1,1)$. Thus the leftmost value after $s$ steps is $A_1=L_s$, with the stage understood.

For an order-$N$ determinant the largest stage is $2N$. This gives the claimed bound on the size of a single grid.

## 2. A series that follows the reductions

All series have rational coefficients. Write $x$ for the indeterminate, $z=64x$ and $c=4-z$. Define
$$
 D_a(g)=\frac ca+g,\quad
 S_b(g)=\frac g{1+bg},\quad
 P_b(g)=\frac{2bg+c}{b^2g+2b}.
$$
All numerical parameters are positive. When $g$ has positive constant coefficient, so do all three outputs, and the denominators are invertible. The Lean proof treats the third equation by multiplication, writing $P_b(g)=p$ in the form $p(b^2g+2b)=2bg+c$.

The useful local identities for $u,v>0$, $B=u+2v$, $A=uB/v$ are
$$
 D_A P_B=P_u S_v,\qquad S_v P_u=P_B D_A. \tag{4}
$$
Products mean composition from right to left. To verify, use the matrices
$$
 D_A=\begin{pmatrix}uB&vc\\0&uB\end{pmatrix},\quad
 P_b=\begin{pmatrix}2b&c\\b^2&2b\end{pmatrix},\quad
 S_v=\begin{pmatrix}1&0\\v&1\end{pmatrix}.
$$
Ordinary multiplication gives $D_A P_B=B^2 P_u S_v$ and $P_B D_A=B^2 S_v P_u$ at the matrix level. The nonzero scalar has no effect on the maps. These parameters apply to a triangle with arms $(u,u,v)$ since the arm formulas give $B=u+2v$ and $A=uB/v$.

**The initial series.** We need a series $H$ with constant term six satisfying
$$
 H=D_1 P_1(H)=6-z-\frac z{2+H}.
$$
Start with $H^{(0)}=6$ and iterate the right side. Each iterate has constant term six. If two inputs differ by a multiple of $x^k$, the outputs differ by a multiple of $x^{k+1}$, by subtracting the fractions. Hence the coefficient of degree $k$ has stabilized by iteration $k+1$. Taking these stable coefficients gives a fixed point by the same estimate. Clearing the denominator yields
$$
 H^2+(64x-4)H+192x-12=0. \tag{5}
$$

**One induction per reduction.** At every stage $s$ we maintain pairs of series $(H_{s,i},Q_{s,i})$ for $i\ge1$ with positive constant terms, satisfying
$$
 H_{s,i}=D_{A_i}(Q_{s,i}),\qquad Q_{s,i}=P_{B_i}(H_{s,i+1}).
$$
Here $A_i,B_i$ refer to stage $s$. Initially take $H_{0,i}=H$ and $Q_{0,i}=H-c$. Now define
$$
 Q_{s+1,i}=S_{v_i}(H_{s,i+1}),\qquad
 H_{s+1,i}=D_{A'_i}(Q_{s+1,i}).
$$
The first identity in (4) gives $H_{s,i}=P_{u_i}(Q_{s+1,i})$. Apply it at $i+1$ and then apply the second identity to get
$$
 Q_{s+1,i}=S_{v_i}P_{u_{i+1}}(Q_{s+1,i+1})
 =P_{B'_i} D_{A'_{i+1}}(Q_{s+1,i+1})
 =P_{B'_i}(H_{s+1,i+1}).
$$
The middle identity uses exactly the update (3). This proves the induction. No limit over grid widths enters this argument.

At the left boundary write $H_s=H_{s,1}$, $W_s=4/H_s$ and $l=L_{s+1}=2u_1$. Since
$$
 H_s=P_{l/2}(H_{s+1}-c/l)
     =\frac{4H_{s+1}}{lH_{s+1}+64x},
$$
we get the key readout
$$
 W_s=L_{s+1}+16xW_{s+1},\qquad [x^a]W_s=16^a L_{s+a+1}. \tag{6}
$$
Thus $M=2W_1$ has coefficients $m_a=2\cdot16^a L_{a+2}$. Equation (6) at $s=0$ and $L_1=2/3$ give $H(2+24xM)=12$. Multiply (5) by $(2+24xM)^2$ and substitute. The result is $2304x[1-(1-16x)M(1+3xM)]=0$. The series ring is an integral domain, so
$$
 (1-16x)M(1+3xM)=1 . \tag{7}
$$

## 3. The Hankel determinant

Consider the symmetric tridiagonal matrix $J$ with rows and columns numbered from zero, diagonal $13,10,10,\ldots$, and every off-diagonal neighbor equal to $3$. All other entries vanish. It acts on finitely supported vectors, so every power used below is well-defined. To see directly why the normalized resistances are its moments, put
$$
 b=1-(1-16x)M,\qquad V_i=M b^i\quad(i\ge0).
$$
Equation (7) yields both
$$
 M=1+x(13M+3Mb),\qquad b=x(3+10b+3b^2).
$$
For the latter identity, subtract its right side from its left side to obtain $(1-16x)(1-(1-16x)M(1+3xM))$. Multiplying by $Mb^i$ now gives
$$
 V_0=1+x(13V_0+3V_1),\qquad
 V_{i+1}=x(3V_i+10V_{i+1}+3V_{i+2}).
$$
The vector of constant terms is $e_0$, the first coordinate vector. The vector of coefficients of each successive power of $x$ is $J$ times its predecessor. Therefore
$$
 m_a=(J^a e_0)_0\quad(a\ge0).
 \tag{8}
$$
In particular the $m_a$ are positive integers and $m_{a+1}\ge13m_a$ by nonnegativity.

By symmetry, $m_{i+j}=\langle J^i e_0,J^j e_0\rangle$. All coordinates of $J^i e_0$ with index greater than $i$ vanish. Its coordinate at $i$ is $3^i$, by induction on $i$. Thus the $N$ columns for $0\le i<N$, restricted to their first $N$ coordinates, form an upper triangular matrix with diagonal $1,3,\ldots,3^{N-1}$. The determinant of their Gram matrix is the square of their determinant. This proves (1).

This last step is the classical Jacobi-moment determinant evaluation, proved here directly. For the general continued-fraction version see [Krattenthaler, *Advanced Determinant Calculus: A Complement*, Theorem 29](https://www.mat.univie.ac.at/~kratt/bedlewo/detcomp.pdf#page=42). The part that ties it to this circuit problem is (3)–(8).

## 4. A finite obstruction to every proposed recurrence

Work over any field of characteristic zero. The rational numbers embed in that field, so all the leading determinants remain nonzero. For every threshold $s\ge0$, order $d\ge0$ and proposed coefficients $a_0,\ldots,a_{d-1}$ there must be some integer $n$ with
$$
 s\le n\le2s+d,\qquad
 m_{n+d}\ne\sum_{j=0}^{d-1}a_jm_{n+j}.
$$
Otherwise the leading matrix of order $s+d+1$ annihilates the vector consisting of $s$ zeros, then $-a_0,\ldots,-a_{d-1},1$. Indeed, row $i$ gives exactly the proposed equation at $n=s+i$. The final coordinate one contradicts invertibility. In particular no such recurrence can hold eventually, even with complex coefficients.

The raw sequence $L_{n+2}$ has the same obstruction. If a recurrence held throughout that window, multiplication by $2\cdot16^{n+d}$ would give a recurrence for $m_n$ with coefficients $16^{d-j}a_j$, contradicting the result above. This proves the nonrecurrence of the normalized numerators in Corollary 13.2 and an analogous statement for the resistances themselves. The reduced numerators are a different sequence and are outside this release.

## 5. Prior work and checks

The printed indexing above occurs in both the [journal article](https://www.fq.math.ca/Papers1/60-5/evans.pdf#page=17) and the [arXiv version](https://arxiv.org/pdf/2207.11200v2#page=17). The authors report numerical evidence for the determinant. Their §13 explains the general rank obstruction to a recurrence, which by itself does not evaluate these determinants. [Left to Solve](https://lefttosolve.com/p/arxiv-2207.11200) and [the associated review](https://github.com/lefttosolve2/open-math-agents/issues/164837) identify the prior Lean result as that general implication, without computing the resistor sequence. The [2024 paper on row recurrences](https://www.fq.math.ca/Papers/62-4/hendel08232024rev2.pdf#page=12) concerns fixed rows of symbolic arrays. Here the row changes with $s$.

Searches by title, identifier, the initial integers, Hankel terminology and citing works found no earlier proof connecting these specific reduced edges to (1). [Kang's work on the triangular grid](https://zenodo.org/records/25634429) concerns a measurement across corners of the original grid. The quantity here is an edge after reductions. Priority remains unverified.

The formalization starts with the unit grid and the explicit star–triangle and series reduction rules. It proves that all used edge values are positive, all contributing triangles are valid, and the sampled edge agrees with the strip at the stated grid sizes. It implements (4)–(8) with formal power series over the rationals, evaluates the standard matrix determinant and proves the recurrence obstruction. A separate elimination proof recovers the same determinant by positive pivots. The Lean strip indexes diagonals from zero. Its entries at index zero correspond to $i=1$ in the text.

The independent exact checks compute the arm incidences of finite grids, then compare the strip recursion, the Jacobi action and direct fraction-free determinants. They do not enter the proof. The note and formalization were produced by OpenAI Codex for @Fierthraix. There has been no independent human peer review.
