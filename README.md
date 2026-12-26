# A determinant formula for triangular resistor grids

Start with a triangular grid of one-ohm resistors. Each reduction removes one row and replaces the resistors by new ones using the star–triangle and series rules. Track a left boundary resistor as the grid shrinks. Its first values are $2/3, 1/2, 13/32, 89/256, 2521/8192$ ohms. Can a fixed linear rule predict all sufficiently late values from a fixed number of previous ones?

**No, even with complex coefficients.** The proof gives a finite interval where every proposed rule must fail. It works by showing that a family of determinants built from the edge resistances consists entirely of powers of nine.

[Research note](GridHankel.pdf) · [Text proof](Proof.md) · [Lean 4 proof](GridHankel.lean) · [Build and axiom reports](Lean-check.txt)

## Which question this answers

[Emily Evans and Russell Jay Hendel, *An Infinite 2-Dimensional Array Associated With Electric Circuits*, The Fibonacci Quarterly 60 (2022), 151–171](https://www.fq.math.ca/Papers1/60-5/evans.pdf) define $L_s$ in [equation (8.1)](https://www.fq.math.ca/Papers1/60-5/evans.pdf#page=12). Take the left edge of triangle $(2s-1,1)$ after $s$ reductions, starting with at least $4s-2$ rows. This measures an edge of the reduced network. The resistance between two corners of the initial grid is a separate problem.

Set $m_t=2\cdot16^t L_{t+2}$ for $t\ge0$. These are the scaled numerators $n'_{t+2}$ in [Conjecture 13.1 and Corollary 13.2](https://www.fq.math.ca/Papers1/60-5/evans.pdf#page=17). They start $1,13,178,2521,36526,\ldots$. For every order $N\ge1$, a single grid with $8N-2$ or more rows suffices, and

$$
\det(m_{i+j})_{0\le i,j<N} = 9^{N(N-1)/2}.
$$

The exponent printed in the conjecture works when $j$ denotes the **order**. The displayed matrix goes through index $j$ inclusive, giving order $j+1$. At $j=2$ its determinant is **729**, while the printed formula gives **9**. The one missing prime in the display makes no difference in that example because $n_5=n'_5=2521$. The theorem for arbitrary orders uses scaled entries throughout. The no-recurrence conclusion applies to those entries and the resistances. Numerators after reducing fractions are a separate sequence.

## What Lean checks

`TriGrid.single_grid` is the main determinant statement, with natural subtraction and the usual empty determinant.

```lean
theorem single_grid (m n : ℕ) (hm : 8*n-2 ≤ m) :
    (momentMatrix (numerator (fun _ => m)) n).det = (9:ℚ)^(n*(n-1)/2)
```

- `TriGrid.gridReduce` defines a step on finite grids. The proof follows the corresponding edges through a strip of triangles, solves a formal power series equation and identifies the coefficients with powers of a symmetric tridiagonal matrix in `TriGrid.moments`. The fixed point and the transfer to finite grids are proved in the file.
- `HankelBridge.gram` and `HankelBridge.hankel_det` turn the moments into a Gram matrix and evaluate its determinant. `TriGrid.finite_hankel` allows a different sufficiently large grid at each stage. `TriGrid.printed_order` gives the formula for order $j+1$. `TriGrid.concrete_failure` and `TriGrid.missing_prime` cover the 22-row example.
- `TriGrid.fails_in_window` and `TriGrid.raw_failure` prove that for every field of characteristic zero, start $s\ge0$, order $d\ge0$ and choice of $d$ coefficients, the rule $f_{n+d}=\sum_{j<d}a_j f_{n+j}$ fails at some $s\le n\le 2s+d$, for $f_n=m_n$ or $L_{n+2}$.

The [earlier formalization review](https://github.com/lefttosolve2/open-math-agents/issues/164837) covers a general implication from a determinant hypothesis. Here the determinant itself is evaluated starting from the finite resistor grid. A literature search found no prior proof of the formula for these edges. Priority remains unverified.

## Reproduction

With elan and Python 3.10 or later, run from a fresh checkout

```sh
lake exe cache get
lake build GridHankel
lake env lean -j1 GridHankel.lean
python3 -B check.py > recount.txt
diff -u counts.txt recount.txt
```

The [clean build](Lean-check.txt) used Lean 4.24.0 commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` and mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The local command was `lean -j1 -M 3900 -o GridHankel.olean GridHankel.lean` with the pinned dependencies on the search path. To handle slow external storage the release libraries were linked with a same-tag shell and module reader built for buffered reads with version checks. The kernel and tactics are unchanged. A second complete build with the [unmodified Lean release executable](Stock-check.txt) returned identical definitions, theorem statements and axiom reports. All 40 axiom reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`.

[Separate exact checks](check.py) use a vertex incidence model for six finite-grid determinants, compare strip and matrix moments through stage 34 and recheck leading determinants through order 16. These checks are independent of the unbounded proof. Run `pdflatex -no-shell-escape GridHankel.tex` twice with a standard TeX Live installation to build the note.

@Fierthraix · [MIT](LICENSE). OpenAI Codex developed the argument, Lean proof, exact checks and exposition. The work has not undergone independent human peer review.
