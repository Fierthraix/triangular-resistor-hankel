import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.IntervalCases

/-!
# The Hankel determinants of a triangular grid of unit resistors

Evans and Hendel (Fibonacci Quarterly 60, 2022, pp. 151–171)
Conjecture 13.1 and Corollary 13.2. The order-n determinant equals
9^(n*(n-1)/2). The printed array uses order j+1, so its exponent
needs the corresponding shift. The entry with a missing prime agrees
with its normalized value for the order-three counterexample.

The principal statements are TriGrid.single_grid, TriGrid.finite_hankel,
TriGrid.printed_order, TriGrid.fails_in_window and TriGrid.raw_failure.
-/
set_option maxHeartbeats 3000000
set_option maxRecDepth 2400

/-!
# The triangular strip
Indices on the diagonals of this strip start at zero. The first entry
of each pair is the left edge, and the second the right and base edges.
-/
namespace TriGrid

def u (p : ℚ × ℚ) : ℚ := p.1*p.2/(p.1+2*p.2)
def v (p : ℚ × ℚ) : ℚ := p.2^2/(p.1+2*p.2)
def newA (u v : ℚ) : ℚ := 2*u+u^2/v
def newB (u v : ℚ) : ℚ := u+2*v

def step (p : ℕ → ℚ × ℚ) (i : ℕ) : ℚ × ℚ :=
  ((match i with
    | 0 => 2*u (p 0)
    | j+1 => newA (u (p (j+1))) (v (p j))),
   newB (u (p (i+1))) (v (p i)))

def strip : ℕ → ℕ → ℚ × ℚ
  | 0, _ => (1,1)
  | s+1, i => step (strip s) i

def valid (p : ℚ × ℚ) := 0 < p.1 ∧ 0 < p.2

theorem arms (p : ℚ × ℚ) (hp : valid p) : 0 < u p ∧ 0 < v p := by
  obtain ⟨a,b⟩ := hp
  unfold u v
  have q := add_pos a (mul_pos (by norm_num : (0:ℚ) < 2) b)
  exact ⟨div_pos (mul_pos a b) q,div_pos (pow_pos b _) q⟩

theorem positive (s i : ℕ) : valid (strip s i) := by
  induction s generalizing i with
  | zero => norm_num [valid,strip]
  | succ s ih =>
    have a := (arms _ (ih i)).1
    have b := (arms _ (ih i)).2
    have c := (arms _ (ih (i+1))).1
    rw [strip]
    constructor
    · cases i with
      | zero => simp only [step]; exact mul_pos (by norm_num) a
      | succ j =>
        have h := (arms _ (ih j)).2
        simp only [step,newA]
        exact add_pos (mul_pos (by norm_num) a) (div_pos (pow_pos a _) h)
    · exact add_pos c (mul_pos (by norm_num) b)

theorem recover (p : ℚ × ℚ) (hp : valid p) :
    newA (u p) (v p) = p.1 ∧ newB (u p) (v p) = p.2 := by
  obtain ⟨a,b⟩ := hp
  unfold u v newA newB
  constructor <;> field_simp
  ring

end TriGrid

/-!
# Local transfer identities
These statements use polynomial equations, so only nonzero factors
are cancelled. No division of a general formal power series is needed.
-/
namespace TriGrid
section Exchange
variable {R : Type*} [CommRing R] [IsDomain R]

def PRel (c b h p : R) := p*(b^2*h + 2*b) = 2*b*h+c

theorem forward {c r t B h p H w : R} (hb : B ≠ 0) (eq : B = r+2*t)
    (hd : r*B*(H-p) = t*c) (hp : PRel c B h p)
    (hs : w*(1+t*h) = h) (hu : 1+t*h ≠ 0) :
    PRel c r w H := by
  unfold PRel at *
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hb) hu)
  subst B
  linear_combination
    (r+2*t)*((r+2*t)*h+2)*hd + r*(r+2*t)*hp +
      (r+2*t)^2*(H*r^2-2*r)*hs

theorem backward {c r t B h p H w : R} (hr : r ≠ 0) (eq : B = r+2*t)
    (hd : r*B*(H-h) = t*c) (hp : PRel c r h p)
    (hs : w*(1+t*p) = p) (hu : 1+t*p ≠ 0) :
    PRel c B H w := by
  unfold PRel at *
  apply mul_left_cancel₀ (mul_ne_zero hr hu)
  subst B
  linear_combination
    ((r+2*t)*p - 2*(1+t*p))*hd + (r+2*t)*hp +
       r*((r+2*t)^2*H+2*(r+2*t))*hs

end Exchange
end TriGrid

/-!
# Unit strip
The initial transfer is obtained as a formal fixed point. Each
substitution gains one power of X. This argument takes place entirely
over the rationals.
-/
namespace TriGrid
open PowerSeries
noncomputable section

abbrev PS := PowerSeries ℚ
def z : PS := 64*X
def c : PS := 4-z
def initStep (h : PS) : PS := 6-z-z*(2+h)⁻¹
def approx : ℕ → PS
  | 0 => 6
  | n+1 => initStep (approx n)

theorem init_const (h : PS) : constantCoeff (initStep h) = 6 := by
  simp [initStep,z,map_ofNat]

theorem approximate (n : ℕ) : constantCoeff (approx n) = 6 := by
  cases n with
  | zero => simp [approx,map_ofNat]
  | succ n => rw [approx,init_const]

theorem gains {h g : PS} (a : constantCoeff h = 6) (b : constantCoeff g = 6)
    (n : ℕ) (d : (X : PS)^n ∣ h-g) : (X : PS)^(n+1) ∣ initStep h - initStep g := by
  have u := PowerSeries.mul_inv_cancel (2+h) (by rw [map_add,map_ofNat,a]; norm_num)
  have v := PowerSeries.mul_inv_cancel (2+g) (by rw [map_add,map_ofNat,b]; norm_num)
  have e : initStep h - initStep g = z*(h-g)*(2+h)⁻¹*(2+g)⁻¹ := by
    unfold initStep
    calc
      _ = z*((2+h)*(2+h)⁻¹)*(2+g)⁻¹ - z*((2+g)*(2+g)⁻¹)*(2+h)⁻¹ := by
        rw [u,v]; ring
      _ = _ := by ring
  obtain ⟨q,dq⟩ := d
  rw [e,dq,pow_succ]
  exact ⟨64*q*(2+h)⁻¹*(2+g)⁻¹,by unfold z; ring⟩

theorem stable (n k : ℕ) (h : n ≤ k) :
    (X : PS)^n ∣ approx k - approx n := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [approx,approx]
      exact gains (approximate k) (approximate n) n (ih k (by omega))

def uniform : PS := PowerSeries.mk fun i => coeff i (approx (i+1))

theorem uniform_const : constantCoeff uniform = 6 := by
  unfold uniform
  rw [constantCoeff_mk,coeff_zero_eq_constantCoeff_apply,approximate]

theorem agrees (n : ℕ) : (X : PS)^n ∣ uniform - approx n := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  have a := X_pow_dvd_iff.mp (stable (i+1) n hi) i (by omega)
  rw [map_sub,sub_eq_zero] at a
  rw [map_sub,sub_eq_zero,uniform,coeff_mk,a]

theorem fixed : uniform = initStep uniform := by
  ext i
  have b := X_pow_dvd_iff.mp (gains uniform_const (approximate i) i (agrees i)) i (by omega)
  rw [map_sub,sub_eq_zero] at b
  rw [b]
  conv => lhs; rw [uniform,coeff_mk,approx]

theorem uniform_quad :
    uniform^2+(64*X-4)*uniform+192*X-12 = 0 := by
  have j := PowerSeries.mul_inv_cancel (2+uniform)
    (by rw [map_add,map_ofNat,uniform_const]; norm_num)
  have a : (uniform-(6-z))*(2+uniform) = -z := by
    have p : uniform-(6-z) = -z*(2+uniform)⁻¹ := by
      have e := fixed
      unfold initStep at e
      rw [neg_mul,←neg_sub,neg_inj]
      exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact (sub_eq_iff_eq_add.mp e.symm))
    rw [p,mul_comm (_ * _),←mul_assoc,mul_comm _ (-z),mul_assoc,j,mul_one]
  unfold z at a
  linear_combination a

end
end TriGrid

/-!
# Propagation of the column

H is the strip value before the first translation. Q is the value
immediately after it. Both have positive constant coefficient. For a
reduction from one row to the next, first perform all local swaps at
old sites, then regroup at the new sites.
-/
namespace TriGrid
open PowerSeries
noncomputable section

def good (h : PS) := 0 < constantCoeff h

theorem nz {h : PS} (p : good h) : h ≠ 0 := by
  intro e; rw [good,e,map_zero] at p; exact lt_irrefl _ p

theorem base_good {a : ℚ} (h : 0 < a) : good (C a) := by
  rw [good,constantCoeff_C]; exact h

def D (a : ℚ) (g : PS) := c*C a⁻¹ + g
def S (b : ℚ) (g : PS) := g*(1+C b*g)⁻¹

theorem d_prop {a : ℚ} (ha : 0 < a) (g : PS) :
    C a*(D a g-g) = c := by
  unfold D
  rw [add_sub_cancel_right,mul_left_comm,←map_mul,mul_inv_cancel₀ ha.ne',map_one,mul_one]

theorem d_good {a : ℚ} {g : PS} (ha : 0 < a) (hg : good g) :
    good (D a g) := by
  unfold good at *
  simp only [D,c,z,map_add,map_sub,map_mul,map_ofNat,constantCoeff_C,constantCoeff_X,
    mul_zero,sub_zero]
  exact add_pos (mul_pos (by norm_num) (inv_pos.mpr ha)) hg

theorem denom {b : ℚ} {g : PS} (hb : 0 < b) (hg : good g) :
    good (1+C b*g) := by
  unfold good at *
  rw [map_add,map_one,map_mul,constantCoeff_C]
  exact add_pos zero_lt_one (mul_pos hb hg)

theorem s_good {b : ℚ} {g : PS} (hb : 0 < b) (hg : good g) :
    good (S b g) := by
  rw [good,S,map_mul,constantCoeff_inv]
  exact mul_pos hg (inv_pos.mpr (denom hb hg))

theorem s_prop {b : ℚ} {g : PS} (hb : 0 < b) (hg : good g) :
    S b g*(1+C b*g) = g := by
  unfold S
  rw [mul_assoc,PowerSeries.inv_mul_cancel _ (show (constantCoeff (1+C b*g)) ≠ 0
    from (show 0 < constantCoeff (1+C b*g) from denom hb hg).ne'),mul_one]

theorem arms_rel {a b A B : ℚ} (hb : 0 < b)
    (hA : newA a b = A) (hB : newB a b = B) {f g : PS}
    (h : C A*(f-g) = c) : C a*C B*(f-g) = C b*c := by
  have e : a*B = b*A := by rw [←hA,←hB]; unfold newB newA; field_simp; ring
  rw [←map_mul,e,map_mul,mul_assoc,h]

def H : ℕ → ℕ → PS
  | 0,_ => uniform
  | s+1,i => D (strip (s+1) i).1 (S (v (strip s i)) (H s (i+1)))

def Q : ℕ → ℕ → PS
  | 0,_ => uniform-c
  | s+1,i => S (v (strip s i)) (H s (i+1))

theorem h_good (s i : ℕ) : good (H s i) := by
  induction s generalizing i with
  | zero => rw [H,good,uniform_const]; norm_num
  | succ s ih =>
    rw [H]
    exact d_good (positive (s+1) i).1 (s_good (arms _ (positive s i)).2 (ih (i+1)))

theorem q_good (s i : ℕ) : good (Q s i) := by
  cases s with
  | zero =>
    simp only [Q,good,c,z,map_mul,map_sub,map_ofNat,constantCoeff_X,uniform_const]
    norm_num
  | succ s =>
    rw [Q]; exact s_good (arms _ (positive s i)).2 (h_good s (i+1))

theorem translate (s i : ℕ) : C (strip s i).1*(H s i-Q s i) = c := by
  cases s with
  | zero => simp [strip,H,Q]
  | succ s =>
    rw [H,Q]
    exact d_prop (positive (s+1) i).1 _

theorem arm_form (s i : ℕ) (p : PRel c (C (strip s i).2) (H s (i+1)) (Q s i)) :
    PRel c (C (u (strip s i))) (Q (s+1) i) (H s i) := by
  have zq := positive s i
  have b := (arms _ zq).2
  obtain ⟨f,g⟩ := recover _ zq
  have k : C (strip s i).2 = (C (u (strip s i)) + 2*C (v (strip s i)) : PS) := by
    exact (congrArg (fun x : ℚ => (C x : PS)) g.symm).trans (by simp [newB,map_ofNat])
  rw [Q]
  exact forward (nz (base_good zq.2)) k (arms_rel b f g (translate s i))
    p (s_prop b (h_good _ _)) (nz (denom b (h_good _ _)))

theorem between (s i : ℕ) : PRel c (C (strip s i).2) (H s (i+1)) (Q s i) := by
  induction s generalizing i with
  | zero =>
    simp only [strip,H,Q,c,z,PRel,map_one]
    linear_combination uniform_quad
  | succ s ih =>
    have a := (arms _ (positive s (i+1))).1
    have b := (arms _ (positive s i)).2
    have f : newA (u (strip s (i+1))) (v (strip s i)) = (strip (s+1) (i+1)).1 := by
      rw [strip]; rfl
    have g : newB (u (strip s (i+1))) (v (strip s i)) = (strip (s+1) i).2 := by
      rw [strip]; rfl
    have k : C (strip (s+1) i).2 =
        (C (u (strip s (i+1))) + 2*C (v (strip s i)) : PS) :=
      (congrArg (fun x : ℚ => (C x : PS)) g.symm).trans (by simp [newB,map_ofNat])
    have w := arm_form s (i+1) (ih (i+1))
    rw [Q]
    exact backward (nz (base_good a)) k (arms_rel b f g (translate (s+1) (i+1))) w
      (s_prop b (h_good _ _)) (nz (denom b (h_good _ _)))

end
end TriGrid

/-!
# From a finite triangular resistor grid to the strip

A triangle is a triple (left, right, base). In the finite grid, both
the row h and diagonal d start at 1. The vertices of (h,d) are
(h-1,d-1), (h,d-1), (h,d). The strip uses the index i = d-1.

The ambient functions are total. Values outside OnGrid are padded with
unit triangles. The lemma finiteInputs shows that no edge in a valid
triangle depends on the padding.
-/
namespace TriGrid

abbrev Triangle := ℚ × ℚ × ℚ
abbrev Grid := ℕ → ℕ → Triangle

abbrev OnGrid (n s h d : ℕ) : Prop :=
  1 ≤ d ∧ d ≤ h ∧ h+s ≤ n

def unitTriangle : Triangle := (1,1,1)

def asTriangle (p : ℚ × ℚ) : Triangle := (p.1,p.2,p.2)

def perimeter (t : Triangle) : ℚ := t.1 + t.2.1 + t.2.2

-- The three arms of the star whose center replaces an upright triangle.
def topArm (t : Triangle) : ℚ := t.1 * t.2.1 / perimeter t
def leftArm (t : Triangle) : ℚ := t.1 * t.2.2 / perimeter t
def rightArm (t : Triangle) : ℚ := t.2.1 * t.2.2 / perimeter t

/-- Join the centers of two old triangles with arms a and b at their
common vertex. When j = k this is a boundary vertex, so the arms are
in series. Otherwise c is the arm of the third incident triangle. -/
def joinArms (j k : ℕ) (a b c : ℚ) : ℚ :=
  if j = k then a + b else a + b + a*b/c

/-- Here m is the number of rows AFTER this reduction. The three new
vertices are the old centers (h,d), (h+1,d), (h+1,d+1). The left,
right and base sides meet the old vertices (h,d-1), (h,d), (h+1,d)
respectively. The third input arm is ignored on each boundary. -/
def gridReduce (m : ℕ) (g : Grid) (h d : ℕ) : Triangle :=
  (joinArms d 1 (leftArm (g h d)) (topArm (g (h+1) d))
     (rightArm (g h (d-1))),
   joinArms d h (rightArm (g h d)) (topArm (g (h+1) (d+1)))
     (leftArm (g h (d+1))),
   joinArms h m (rightArm (g (h+1) d)) (leftArm (g (h+1) (d+1)))
     (topArm (g (h+2) (d+1))))

/-- Grid initially of side length n, after s simultaneous row reductions. -/
def finiteGrid (n : ℕ) : ℕ → Grid
  | 0 => fun _ _ => unitTriangle
  | s+1 => fun h d =>
      if OnGrid n (s+1) h d then
        gridReduce (n-(s+1)) (finiteGrid n s) h d
      else unitTriangle

theorem finiteInputs {n s h d : ℕ} (hgrid : OnGrid n (s+1) h d) :
    OnGrid n s h d ∧ OnGrid n s (h+1) d ∧ OnGrid n s (h+1) (d+1) ∧
    (d ≠ 1 → OnGrid n s h (d-1)) ∧
    (d ≠ h → OnGrid n s h (d+1)) ∧
    (h ≠ n-(s+1) → OnGrid n s (h+2) (d+1)) := by
  unfold OnGrid at *
  omega

theorem finiteStep {n s h d : ℕ} (hgrid : OnGrid n (s+1) h d) :
    finiteGrid n (s+1) h d = gridReduce (n-(s+1)) (finiteGrid n s) h d := by
  simp only [finiteGrid, if_pos hgrid]

def trianglePositive (t : Triangle) : Prop := 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2

theorem starPositive {t : Triangle} (ht : trianglePositive t) :
    0 < topArm t ∧ 0 < leftArm t ∧ 0 < rightArm t := by
  obtain ⟨a,b,c⟩ := ht
  have hp : 0 < perimeter t := add_pos (add_pos a b) c
  exact ⟨div_pos (mul_pos a b) hp, div_pos (mul_pos a c) hp, div_pos (mul_pos b c) hp⟩

private theorem joinArmsPositive (j k : ℕ) {a b c : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 0 < joinArms j k a b c := by
  unfold joinArms
  split
  · exact add_pos ha hb
  · exact add_pos (add_pos ha hb) (div_pos (mul_pos ha hb) hc)

theorem finitePositive (n s h d : ℕ) : trianglePositive (finiteGrid n s h d) := by
  have e : trianglePositive unitTriangle := by norm_num [trianglePositive,unitTriangle]
  induction s generalizing h d with
  | zero => exact e
  | succ s ih =>
    simp only [finiteGrid]
    split
    · have p (r i : ℕ) := starPositive (ih r i)
      exact ⟨joinArmsPositive d 1 (p h d).2.1 (p (h+1) d).1 (p h (d-1)).2.2,
        joinArmsPositive d h (p h d).2.2 (p (h+1) (d+1)).1 (p h (d+1)).2.1,
        joinArmsPositive h (n-(s+1)) (p (h+1) d).2.2 (p (h+1) (d+1)).2.1
          (p (h+2) (d+1)).1⟩
    · exact e

private theorem topUniform (p : ℚ × ℚ) : topArm (asTriangle p) = u p := by
  change p.1*p.2/(p.1+p.2+p.2) = p.1*p.2/(p.1+2*p.2)
  rw [show p.1+p.2+p.2 = p.1+2*p.2 by ring]

private theorem leftUniform (p : ℚ × ℚ) : leftArm (asTriangle p) = u p :=
  topUniform p

private theorem rightUniform (p : ℚ × ℚ) : rightArm (asTriangle p) = v p := by
  change p.2*p.2/(p.1+p.2+p.2) = p.2^2/(p.1+2*p.2)
  rw [show p.1+p.2+p.2 = p.1+2*p.2 by ring, pow_two]

private theorem joinUniform {j k : ℕ} {a b : ℚ} (h : j ≠ k) (ha : 0 < a) :
    joinArms j k b a a = newB a b := by
  rw [joinArms, if_neg h, newB]
  field_simp; ring

private theorem leftFromStrip (g : Grid) (p : ℕ → ℚ × ℚ) (m h i : ℕ)
    (a : g h (i+1) = asTriangle (p i))
    (b : g (h+1) (i+1) = asTriangle (p i))
    (prev : ∀ j, i = j+1 → g h (j+1) = asTriangle (p j)) :
    (gridReduce m g h (i+1)).1 = (step p i).1 := by
  change joinArms (i+1) 1 (leftArm (g h (i+1))) (topArm (g (h+1) (i+1)))
    (rightArm (g h (i+1-1))) = _
  rw [a,b,leftUniform,topUniform,joinArms]
  cases i with
  | zero =>
    rw [if_pos (by omega)]
    change u (p 0) + u (p 0) = 2*u (p 0)
    ring
  | succ j =>
    have e : g h (j.succ+1-1) = asTriangle (p j) := prev j rfl
    rw [if_neg (by omega),e,rightUniform]
    change u (p (j+1)) + u (p (j+1)) + u (p (j+1))*u (p (j+1))/v (p j) =
      newA (u (p (j+1))) (v (p j))
    unfold newA
    ring

private theorem rightFromStrip (g : Grid) (s m h i : ℕ)
    (hr : i+1 < h)
    (a : g h (i+1) = asTriangle (strip s i))
    (b : g (h+1) (i+2) = asTriangle (strip s (i+1)))
    (c : g h (i+2) = asTriangle (strip s (i+1))) :
    (gridReduce m g h (i+1)).2.1 = (step (strip s) i).2 := by
  change joinArms (i+1) h (rightArm (g h (i+1))) (topArm (g (h+1) (i+2)))
    (leftArm (g h (i+2))) = _
  rw [a,b,c,rightUniform,topUniform,leftUniform]
  exact joinUniform (ne_of_lt hr) (arms _ (positive s (i+1))).1

private theorem baseFromStrip (g : Grid) (s m h i : ℕ)
    (hb : h < m)
    (a : g (h+1) (i+1) = asTriangle (strip s i))
    (b : g (h+1) (i+2) = asTriangle (strip s (i+1)))
    (c : g (h+2) (i+2) = asTriangle (strip s (i+1))) :
    (gridReduce m g h (i+1)).2.2 = (step (strip s) i).2 := by
  change joinArms h m (rightArm (g (h+1) (i+1))) (leftArm (g (h+1) (i+2)))
    (topArm (g (h+2) (i+2))) = _
  rw [a,b,c,rightUniform,leftUniform,topUniform]
  exact joinUniform (ne_of_lt hb) (arms _ (positive s (i+1))).1

/-- Both right and bottom margins at least s guarantee all three strip values. -/
theorem finiteStrip (n s h i : ℕ) (hr : i+1+s ≤ h) (hb : h+s+s ≤ n) :
    finiteGrid n s h (i+1) = asTriangle (strip s i) := by
  induction s generalizing h i with
  | zero => rfl
  | succ s ih =>
    have hv : OnGrid n (s+1) h (i+1) := by unfold OnGrid; omega
    rw [finiteStep hv, strip]
    unfold asTriangle
    apply Prod.ext
    · apply leftFromStrip (finiteGrid n s) (strip s) (n-(s+1)) h i
      · exact ih h i (by omega) (by omega)
      · exact ih (h+1) i (by omega) (by omega)
      · intro j hj
        exact ih h j (by omega) (by omega)
    · apply Prod.ext
      · exact rightFromStrip (finiteGrid n s) s (n-(s+1)) h i (by omega)
          (ih h i (by omega) (by omega))
          (ih (h+1) (i+1) (by omega) (by omega))
          (ih h (i+1) (by omega) (by omega))
      · exact baseFromStrip (finiteGrid n s) s (n-(s+1)) h i (by omega)
          (ih (h+1) i (by omega) (by omega))
          (ih (h+1) (i+1) (by omega) (by omega))
          (ih (h+2) (i+1) (by omega) (by omega))

/-- The left edge needs only s-1 cells of clearance on both sides. -/
theorem finiteLeft (n s h i : ℕ) (hs : 1 ≤ s)
    (hr : i+1+(s-1) ≤ h) (hb : h+s+(s-1) ≤ n) :
    (finiteGrid n s h (i+1)).1 = (strip s i).1 := by
  cases s with
  | zero => omega
  | succ s =>
    have hv : OnGrid n (s+1) h (i+1) := by unfold OnGrid; omega
    rw [finiteStep hv,strip]
    apply leftFromStrip (finiteGrid n s) (strip s) (n-(s+1)) h i
    · exact finiteStrip n s h i (by omega) (by omega)
    · exact finiteStrip n s (h+1) i (by omega) (by omega)
    · intro j hj
      exact finiteStrip n s h j (by omega) (by omega)

/-- A right edge needs s cells at the right and s-1 at the bottom. -/
theorem finiteRight (n s h i : ℕ) (hs : 1 ≤ s)
    (hr : i+1+s ≤ h) (hb : h+s+(s-1) ≤ n) :
    (finiteGrid n s h (i+1)).2.1 = (strip s i).2 := by
  cases s with
  | zero => omega
  | succ s =>
    have hv : OnGrid n (s+1) h (i+1) := by unfold OnGrid; omega
    rw [finiteStep hv,strip]
    exact rightFromStrip (finiteGrid n s) s (n-(s+1)) h i (by omega)
      (finiteStrip n s h i (by omega) (by omega))
      (finiteStrip n s (h+1) (i+1) (by omega) (by omega))
      (finiteStrip n s h (i+1) (by omega) (by omega))

/-- All sampled left edges in column s, at the published grid-size threshold. -/
theorem columnLeft (n s i : ℕ) (hs : 1 ≤ s) (hn : 4*s-2 ≤ n) (hi : i < s) :
    (finiteGrid n s (2*s-1) (i+1)).1 = (strip s i).1 :=
  finiteLeft n s (2*s-1) i hs (by omega) (by omega)

/-- The sampled right edges exclude the last diagonal, which may itself
touch the right boundary of the finite grid. -/
theorem columnRight (n s i : ℕ) (hs : 1 ≤ s) (hn : 4*s-2 ≤ n) (hi : i+1 < s) :
    (finiteGrid n s (2*s-1) (i+1)).2.1 = (strip s i).2 :=
  finiteRight n s (2*s-1) i hs (by omega) (by omega)

theorem leftDiagonalValid (n s : ℕ) (hs : 1 ≤ s) (hn : 4*s-2 ≤ n) :
    OnGrid n s (2*s-1) 1 := by
  unfold OnGrid
  omega

/-- The sampled leftmost edge in Evans–Hendel (8.1) is the first strip entry. -/
theorem leftDiagonal (n s : ℕ) (hs : 1 ≤ s) (hn : 4*s-2 ≤ n) :
    (finiteGrid n s (2*s-1) 1).1 = (strip s 0).1 :=
  columnLeft n s 0 hs hn (by omega)

end TriGrid

/-!
An algebraic bridge from the strip transfer to the Jacobi moments.
Readout records the coefficient laws used in the proof. The intended
ring R is Q[[x]], with indeterminate x. Construction of the effective
strip series from the resistor network appears in namespace TriGrid.
-/
namespace HankelBridge
variable {R : Type*} [CommRing R]

def action (v : ℕ → ℚ) : ℕ → ℚ
  | 0 => 13 * v 0 + 3 * v 1
  | i+1 => 3 * v i + 10 * v (i+1) + 3 * v (i+2)

def col : ℕ → ℕ → ℚ
  | 0 => fun i => if i = 0 then 1 else 0
  | n+1 => action (col n)

structure Readout (R : Type*) [CommRing R] (x : R) where
  coeff : ℕ → R → ℚ
  add : ∀ n a b, coeff n (a+b) = coeff n a + coeff n b
  natMul : ∀ n (k : ℕ) a, coeff n ((k:R)*a) = (k:ℚ)*coeff n a
  one0 : coeff 0 1 = 1
  oneS : ∀ n, coeff (n+1) 1 = 0
  zeroX : ∀ a, coeff 0 (x*a) = 0
  nextX : ∀ n a, coeff (n+1) (x*a) = coeff n a

variable {x : R}

namespace Readout
variable (C : Readout R x)

theorem by2 (n : ℕ) (a : R) : C.coeff n (2*a) = 2*C.coeff n a := by
  simpa using C.natMul n 2 a
theorem by3 (n : ℕ) (a : R) : C.coeff n (3*a) = 3*C.coeff n a := by
  simpa using C.natMul n 3 a
theorem by10 (n : ℕ) (a : R) : C.coeff n (10*a) = 10*C.coeff n a := by
  simpa using C.natMul n 10 a
theorem by13 (n : ℕ) (a : R) : C.coeff n (13*a) = 13*C.coeff n a := by
  simpa using C.natMul n 13 a
theorem by16 (n : ℕ) (a : R) : C.coeff n (16*a) = 16*C.coeff n a := by
  simpa using C.natMul n 16 a

theorem peel (L W : ℕ → R)
    (hstep : ∀ s, W s = L s + x*(16*W (s+1)))
    (hc : ∀ s n, C.coeff (n+1) (L s) = 0) (n s : ℕ) :
    C.coeff n (W s) = 16^n * C.coeff 0 (L (s+n)) := by
  induction n generalizing s with
  | zero => rw [hstep s, C.add, C.zeroX]; simp
  | succ n ih =>
    rw [hstep s, C.add, hc, C.nextX, C.by16, ih, pow_succ,
      show s+1+n = s+n.succ by omega]
    ring

theorem jacobi (V : ℕ → R)
    (hv0 : V 0 = 1+x*(13*V 0+3*V 1))
    (hvi : ∀ i, V (i+1) = x*(3*V i + 10*V (i+1) + 3*V (i+2)))
    (n i : ℕ) : C.coeff n (V i) = col n i := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => rw [hv0, C.add, C.one0, C.zeroX]; simp [col]
    | succ j => rw [hvi j, C.zeroX]; simp [col]
  | succ n ih =>
    cases i with
    | zero =>
      rw [hv0, C.add, C.oneS, C.nextX, C.add, C.by13, C.by3,
          ih 0, ih 1, zero_add]
      rfl
    | succ j =>
      rw [hvi j, C.nextX, C.add, C.add, C.by3, C.by10, C.by3,
          ih j, ih (j+1), ih (j+2)]
      rfl
end Readout

/-- The quadratic equation for the ordinary generating function determines
the spectral measure of the tridiagonal action at e₀, coefficientwise. -/
theorem quadraticToMoments (C : Readout R x) (m : R)
    (hm : (1-16*x)*m*(1+3*x*m) = 1) (n : ℕ) :
    C.coeff n m = col n 0 := by
  let b := 1-(1-16*x)*m
  let V := fun i : ℕ => m*b^i
  have hb : b = x*(3+10*b+3*b^2) := by
    calc
      b = x*(3+10*b+3*b^2)+(1-16*x)*(1-(1-16*x)*m*(1+3*x*m)) := by
        dsimp [b]
        ring
      _ = _ := by rw [hm]; ring
  have hv0 : V 0 = 1+x*(13*V 0+3*V 1) := by
    calc
      V 0 = (1-16*x)*m*(1+3*x*m)+x*(13*V 0+3*V 1) := by
        dsimp [V,b]
        ring
      _ = _ := by rw [hm]
  have hvi (i : ℕ) : V (i+1) = x*(3*V i+10*V (i+1)+3*V (i+2)) := by
    calc
      V (i+1) = (m*b^i)*b := by dsimp [V]; rw [pow_succ]; ring
      _ = (m*b^i)*(x*(3+10*b+3*b^2)) := congrArg (fun a => (m*b^i)*a) hb
      _ = _ := by dsimp [V]; rw [pow_add b i 2, pow_succ b i]; ring
  simpa only [V,pow_zero,mul_one] using C.jacobi V hv0 hvi n 0

section Integral
variable [IsDomain R]

/-- h is the unit half-strip series at z = 64x. -/
theorem quadratic (h m : R) (hx : 2304*x ≠ 0)
    (hh : h^2+(64*x-4)*h+192*x-12 = 0)
    (hm : h*(2+24*x*m) = 12) :
    (1-16*x)*m*(1+3*x*m) = 1 := by
  let p := 2+24*x*m
  have hp : h*p = 12 := hm
  have eq : (2304*x)*(1-(1-16*x)*m*(1+3*x*m)) = 0 := by
    calc
      _ = 144+(64*x-4)*12*p+(192*x-12)*p^2 := by dsimp [p]; ring
      _ = (h*p)^2+(64*x-4)*(h*p)*p+(192*x-12)*p^2 := by rw [hp]; ring
      _ = (h^2+(64*x-4)*h+192*x-12)*p^2 := by ring
      _ = 0 := by rw [hh,zero_mul]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left hx)).symm

/-- At each step v is the input to P_u after regrouping, l = 2u.
The hypotheses are the two fractional linear maps with denominators cleared. -/
theorem transfer (h k l v w y : R) (hn : h ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0)
    (hw : h*w = 4) (hy : k*y = 4)
    (hv : l*v + (4-64*x) = l*k)
    (hp : h*(l^2*v+4*l) = 4*(l*v+4-64*x)) :
    w = l+x*(16*y) := by
  have h1 : h*(l*k+64*x) = 4*k := by
    apply mul_left_cancel₀ hl
    calc
      l*(h*(l*k+64*x)) = h*(l^2*v+4*l) := by rw [← hv]; ring
      _ = 4*(l*v+4-64*x) := hp
      _ = l*(4*k) := by rw [show l*(4*k) = 4*(l*k) by ring, ← hv]; ring
  have h2 : l*k+64*x = w*k := by
    apply mul_left_cancel₀ hn
    rw [h1, ← mul_assoc, hw]
  apply mul_left_cancel₀ hk
  calc
    k*w = l*k+64*x := by rw [h2,mul_comm]
    _ = k*l+x*(16*(k*y)) := by rw [hy]; ring
    _ = k*(l+x*(16*y)) := by ring

/-- W s = 4 / H_s(64x) and L s is the left boundary resistance at
reduction s+1. Under the transfer equations their normalized coefficients
are the entries of successive Jacobi columns. -/
theorem bridge (C : Readout R x) (H L V W : ℕ → R) (hx : 2304*x ≠ 0)
    (hh : (H 0)^2+(64*x-4)*H 0+192*x-12 = 0)
    (h0 : 3*L 0 = 2) (hH : ∀ s, H s ≠ 0) (hL : ∀ s, L s ≠ 0)
    (hc : ∀ s n, C.coeff (n+1) (L s) = 0)
    (hw : ∀ s, H s * W s = 4)
    (hv : ∀ s, L s * V s + (4-64*x) = L s * H (s+1))
    (hp : ∀ s, H s * ((L s)^2 * V s + 4 * L s) = 4*(L s * V s+4-64*x))
    (n : ℕ) :
    2*16^n*C.coeff 0 (L (n+1)) = col n 0 := by
  have step (s : ℕ) : W s = L s + x*(16*W (s+1)) :=
    transfer (H s) (H (s+1)) (L s) (V s) (W s) (W (s+1))
      (hH s) (hH (s+1)) (hL s) (hw s) (hw (s+1)) (hv s) (hp s)
  have hi : H 0*(2+24*x*(2*W 1)) = 12 := by
    have h : 2+24*x*(2*W 1) = 3*W 0 := by
      rw [step 0, mul_add, h0]
      ring
    rw [h, show H 0*(3*W 0) = 3*(H 0*W 0) by ring, hw 0]
    ring
  have g := quadraticToMoments C (2*W 1) (quadratic (H 0) (2*W 1) hx hh hi) n
  rw [C.by2, C.peel L W step hc n 1, Nat.add_comm 1 n, ← mul_assoc] at g
  exact g
end Integral
end HankelBridge

/-!
# Triangular factors and exact elimination of the Hankel matrices

Here col i is the ith Krylov vector. No truncation error occurs when
the first vector in the dot product is supported below the cutoff.
-/
namespace HankelBridge
open Finset

theorem band (i j : ℕ) (h : i < j) : col i j = 0 := by
  induction i generalizing j with
  | zero => simp [col,show j ≠ 0 by omega]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [col,action,ih j (by omega),ih (j+1) (by omega),ih (j+2) (by omega)]
      ring

theorem tip (i : ℕ) : col i i = 3^i := by
  induction i with
  | zero => simp [col]
  | succ i ih =>
    rw [col,action,band i (i+1) (by omega),band i (i+2) (by omega),ih,pow_succ]
    ring

def dot (n : ℕ) (v w : ℕ → ℚ) := ∑ j ∈ range n, v j*w j

theorem boundary (n : ℕ) (v w : ℕ → ℚ) :
    dot (n+1) (action v) w - dot (n+1) v (action w) =
      3*(v (n+1)*w n - v n*w (n+1)) := by
  unfold dot
  induction n with
  | zero => simp [action]; ring
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (fun i => v i*action w i) (n+1),action,action]
    linarith only [ih]

theorem gram (n i j : ℕ) (hi : i < n) : dot n (col i) (col j) = col (i+j) 0 := by
  induction i generalizing j with
  | zero =>
    rw [Nat.zero_add]
    unfold dot
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simp [col]
      | succ n =>
        rw [sum_range_succ,band 0 (n+1) (by omega),zero_mul,add_zero]
        exact ih (by omega)
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h := boundary n (col i) (col j)
      rw [band i n (by omega),band i (n+1) (by omega)] at h
      rw [col,show i.succ+j = i+(j+1) by omega,←ih (j+1) (by omega),show col (j+1) = action (col j) by rfl]
      linarith only [h]

abbrev ArrayQ := ℕ → ℕ → ℚ

/-- The trailing Gram matrix after s columns have been eliminated. -/
def tail (s i j : ℕ) : ℚ :=
  col (s+i+(s+j)) 0 - dot s (col (s+i)) (col (s+j))

theorem at_zero (i j : ℕ) : tail 0 i j = col (i+j) 0 := by
  simp [tail,dot]

theorem edge (s j : ℕ) : tail s 0 j = 3^s*col (s+j) s := by
  unfold tail
  rw [Nat.add_zero, ←gram (s+1) s (s+j) (by omega)]
  unfold dot
  rw [sum_range_succ,tip]
  ring

theorem symmetric (s i j : ℕ) : tail s i j = tail s j i := by
  unfold tail dot
  rw [Nat.add_comm (s+i) (s+j)]
  simp only [mul_comm]

theorem pivot (s : ℕ) : tail s 0 0 = 9^s := by
  rw [edge,Nat.add_zero,tip,←mul_pow]; norm_num

/-- One exact elimination step, valid here because every pivot is positive. -/
def schur (a : ArrayQ) : ArrayQ := fun i j =>
  a (i+1) (j+1) - a (i+1) 0 * a 0 (j+1) / a 0 0

theorem eliminate (s : ℕ) : schur (tail s) = tail (s+1) := by
  funext i j
  unfold schur
  rw [symmetric s (i+1) 0,edge,edge,pivot]
  have e (u v : ℚ) : (3^s*u)*(3^s*v)/9^s = u*v := by
    rw [div_eq_iff (by positivity : (9:ℚ)^s ≠ 0),show (9:ℚ) = 3*3 by norm_num,mul_pow]
    ring
  rw [e]
  unfold tail dot
  rw [show s+(i+1) = s+1+i by omega,show s+(j+1) = s+1+j by omega]
  rw [sum_range_succ _ s]
  ring

/-- Gaussian elimination with no row exchanges. None records a zero
pivot, in which case this algorithm makes no determinant claim. -/
def gauss : ℕ → ArrayQ → Option ℚ
  | 0, _ => some 1
  | n+1, a =>
    if a 0 0 = 0 then none else (gauss n (schur a)).map (fun x => a 0 0*x)

theorem evaluate (s n : ℕ) :
    gauss n (tail s) = some (9^(n*s+n*(n-1)/2)) := by
  induction n generalizing s with
  | zero => simp [gauss]
  | succ n ih =>
    rw [gauss,pivot,if_neg (by positivity),eliminate,ih,Option.map_some,←pow_add]
    have p : n*(n-1) + 2*n = (n+1)*n := by
      cases n with
      | zero => rfl
      | succ n => rw [Nat.succ_sub_one]; ring
    rw [show s+(n*(s+1)+n*(n-1)/2) =
      (n+1)*s+(n+1)*(n+1-1)/2 by rw [Nat.add_sub_cancel,Nat.add_mul,Nat.mul_add]; omega]

theorem hankel (n : ℕ) :
    gauss n (fun i j => col (i+j) 0) = some (9^(n*(n-1)/2)) := by
  have e : (fun i j => col (i+j) 0) = tail 0 := funext fun i => funext fun j =>
    (at_zero i j).symm
  rw [e,evaluate]; simp

end HankelBridge

/-!
# Ordinary Hankel determinants and the eventual recurrence obstruction

All matrix indices start at zero. A recurrence starting at an arbitrary
threshold s would produce a kernel vector after s leading zeroes are
prepended to its coefficients. This also works over any extension field
of the rationals, without an order or a positivity assumption there.
-/
namespace HankelBridge
open Finset

def momentMatrix {K : Type*} (m : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of (fun (i j : Fin n) => m (i.val + j.val))

def krylov (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of (fun (i j : Fin n) => col j.val i.val)

theorem moment_gram (n : ℕ) :
    momentMatrix (fun r => col r 0) n = (krylov n).transpose * krylov n := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  change col (i.val+j.val) 0 = ∑ k : Fin n, col i.val k.val * col j.val k.val
  rw [Fin.sum_univ_eq_sum_range (fun k => col i.val k * col j.val k) n]
  exact (gram n i.val j.val i.isLt).symm

theorem krylov_det (n : ℕ) :
    (krylov n).det = (3 : ℚ)^(n*(n-1)/2) := by
  have ht : (krylov n).BlockTriangular id := by
    intro i j hij
    exact band j.val i.val hij
  calc
    _ = ∏ i : Fin n, krylov n i i := Matrix.det_of_upperTriangular ht
    _ = ∏ i : Fin n, (3 : ℚ)^i.val := by
      refine prod_congr rfl ?_
      intro i _
      exact tip i.val
    _ = ∏ i ∈ range n, (3 : ℚ)^i := Fin.prod_univ_eq_prod_range (fun i => (3 : ℚ)^i) n
    _ = (3 : ℚ)^(∑ i ∈ range n, i) := prod_pow_eq_pow_sum (range n) (fun i => i) (3 : ℚ)
    _ = _ := by rw [Finset.sum_range_id]

/-- This is the determinant in Mathlib, including the order-zero case. -/
theorem hankel_det (n : ℕ) :
    (momentMatrix (fun r => col r 0) n).det = (9 : ℚ)^(n*(n-1)/2) := by
  rw [moment_gram, Matrix.det_mul, Matrix.det_transpose, krylov_det, ← mul_pow]; norm_num

/-- Agreement of exact elimination and the ordinary determinant on this family. -/
theorem gauss_eq_det (n : ℕ) :
    gauss n (fun i j => col (i+j) 0) =
      some ((momentMatrix (fun r => col r 0) n).det) := by
  rw [hankel, hankel_det]

section Tail
variable {K : Type*} [Field K]

/-- For an arbitrary sequence over a field, invertibility of the leading
Hankel matrix of size s+d precludes every nonzero relation of length d
on the s+d successive windows beginning at index s. -/
theorem tail_independent (m : ℕ → K) (s d : ℕ) (b : ℕ → K)
    (hn : (momentMatrix m (s+d)).det ≠ 0)
    (hr : ∀ n, s ≤ n → n < s+(s+d) → (∑ j ∈ range d, m (n+j) * b j) = 0) :
    ∀ j < d, b j = 0 := by
  let pad : ℕ → K := fun t => if t < s then 0 else b (t-s)
  let v : Fin (s+d) → K := fun j => pad j.val
  have hv : (momentMatrix m (s+d)).mulVec v = 0 := by
    funext i
    change (∑ j : Fin (s+d), m (i.val+j.val) * pad j.val) = 0
    rw [Fin.sum_univ_eq_sum_range (fun j => m (i.val+j) * pad j) (s+d),
        Finset.sum_range_add]
    have hfirst : (∑ j ∈ range s, m (i.val+j) * pad j) = 0 := by
      apply sum_eq_zero
      intro j hj
      simp [pad, mem_range.mp hj]
    rw [hfirst, zero_add]
    calc
      _ = ∑ j ∈ range d, m (i.val+s+j) * b j := by
        refine sum_congr rfl ?_
        intro j _
        dsimp only [pad]
        rw [if_neg (show ¬ s+j < s by omega), show s+j-s = j by omega,
          Nat.add_assoc]
      _ = 0 := hr (i.val+s) (by omega) (by omega)
  have hinj : Function.Injective (momentMatrix m (s+d)).mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hn
  have hz : v = 0 := hinj (hv.trans (Matrix.mulVec_zero (momentMatrix m (s+d))).symm)
  intro j hj
  have h := congrFun hz ⟨s+j, by omega⟩
  change pad (s+j) = 0 at h
  dsimp only [pad] at h
  rw [if_neg (show ¬ s+j < s by omega), show s+j-s = j by omega] at h
  exact h

/-- The coefficients are in increasing shift order, from m n through
m (n+d-1). The threshold s is unrestricted. -/
theorem no_finite_recurrence_of_det (m : ℕ → K) (s d : ℕ) (a : ℕ → K)
    (hn : (momentMatrix m (s+(d+1))).det ≠ 0) :
    ¬ (∀ n, s ≤ n → n < s+(s+(d+1)) → m (n+d) = ∑ j ∈ range d, a j * m (n+j)) := by
  intro hr
  let b : ℕ → K := fun j => if j = d then 1 else -a j
  have hlast : b d = 1 := by simp [b]
  have rel (n : ℕ) (hs : s ≤ n) (hu : n < s+(s+(d+1))) :
      (∑ j ∈ range (d+1), m (n+j) * b j) = 0 := by
    have hneg : (∑ j ∈ range d, m (n+j) * b j) =
        -(∑ j ∈ range d, a j * m (n+j)) := by
      rw [← Finset.sum_neg_distrib]
      refine sum_congr rfl ?_
      intro j hj
      have hne : j ≠ d := ne_of_lt (mem_range.mp hj)
      dsimp only [b]
      rw [if_neg hne, mul_neg, mul_comm]
    rw [sum_range_succ, hneg, hlast, mul_one, ← hr n hs hu, neg_add_cancel]
  have hz := tail_independent m s (d+1) b hn rel d (Nat.lt_succ_self d)
  exact one_ne_zero (hlast.symm.trans hz)

theorem no_recurrence_of_det (m : ℕ → K) (s d : ℕ) (a : ℕ → K)
    (hn : (momentMatrix m (s+(d+1))).det ≠ 0) :
    ¬ (∀ n ≥ s, m (n+d) = ∑ j ∈ range d, a j * m (n+j)) :=
  fun hr => no_finite_recurrence_of_det m s d a hn (fun n hs _ => hr n hs)

end Tail

/-- No eventual rational recurrence, for any threshold and any order. -/
theorem no_eventual (s d : ℕ) (a : ℕ → ℚ) :
    ¬ (∀ n ≥ s, col (n+d) 0 = ∑ j ∈ range d, a j * col (n+j) 0) := by
  apply no_recurrence_of_det (fun r => col r 0) s d a
  rw [hankel_det]
  positivity

section BaseChange
variable (K : Type*) [Field K] [CharZero K]

theorem hankel_det_cast (n : ℕ) :
    (momentMatrix (fun r => (col r 0 : K)) n).det =
      (↑((9 : ℚ)^(n*(n-1)/2)) : K) := by
  change ((Rat.castHom K).mapMatrix (momentMatrix (fun r => col r 0) n)).det =
    (Rat.castHom K) ((9 : ℚ)^(n*(n-1)/2))
  rw [← RingHom.map_det, hankel_det]

/-- More generally the recurrence coefficients can belong to any
characteristic-zero field, including the complex numbers. -/
theorem no_eventual_cast (s d : ℕ) (a : ℕ → K) :
    ¬ (∀ n ≥ s, (col (n+d) 0 : K) = ∑ j ∈ range d, a j * (col (n+j) 0 : K)) := by
  apply no_recurrence_of_det (fun r => (col r 0 : K)) s d a
  rw [hankel_det_cast, Rat.cast_ne_zero]
  positivity

/-- In fact, one failed equation is guaranteed in a specified finite interval. -/
theorem finite_obstruction (s d : ℕ) (a : ℕ → K) :
    ∃ n, s ≤ n ∧ n ≤ 2*s+d ∧
      (col (n+d) 0 : K) ≠ ∑ j ∈ range d, a j * (col (n+j) 0 : K) := by
  have hn : (momentMatrix (fun r => (col r 0 : K)) (s+(d+1))).det ≠ 0 := by
    rw [hankel_det_cast, Rat.cast_ne_zero]
    positivity
  by_contra h
  apply no_finite_recurrence_of_det (fun r => (col r 0 : K)) s d a hn
  intro n hl hu
  by_contra he
  exact h ⟨n, hl, by omega, he⟩

end BaseChange

/-- Interface for any sequence identified by the strip-to-moment bridge. -/
theorem normalized_results (m : ℕ → ℚ) (hm : ∀ r, m r = col r 0) :
    (∀ n, (momentMatrix m n).det = (9 : ℚ)^(n*(n-1)/2)) ∧
    (∀ (s d : ℕ) (a : ℕ → ℚ),
      ¬ (∀ n ≥ s, m (n+d) = ∑ j ∈ range d, a j * m (n+j))) := by
  have e : m = fun r => col r 0 := funext hm
  rw [e]
  exact ⟨hankel_det, no_eventual⟩
end HankelBridge

/-!
# From finite networks to determinants
The grid size may be chosen independently for each reduction stage.
The normalized coefficient agrees also on the smallest admissible grid.
-/
namespace TriGrid
open PowerSeries HankelBridge Finset
noncomputable section

def reading : Readout PS X where
  coeff := fun n a => coeff n a
  add := fun n a b => map_add (coeff n) a b
  natMul := by
    intro n k a
    rw [←coeff_C_mul, map_natCast]
  one0 := coeff_zero_one
  oneS := by intro n; rw [coeff_one]; simp
  zeroX := coeff_zero_X_mul
  nextX := fun n a => coeff_succ_X_mul n a

def L (s : ℕ) : PS := C (strip (s+1) 0).1
def W (s : ℕ) : PS := (H s 0)⁻¹*4

theorem l_base : 3*L 0 = 2 := by
  have e : 3*(strip 1 0).1 = 2 := by norm_num [strip,step,u]
  unfold L
  simpa [map_ofNat] using congrArg (fun a : ℚ => (C a : PS)) e

theorem wp (s : ℕ) : H s 0*W s = 4 := by
  have h : 0 < constantCoeff (H s 0) := h_good s 0
  rw [W,←mul_assoc,PowerSeries.mul_inv_cancel _ h.ne',one_mul]

theorem shift (s : ℕ) :
    L s * Q (s+1) 0 + (4-64*X) = L s * H (s+1) 0 := by
  have h := translate (s+1) 0
  rw [mul_sub] at h
  exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp h).symm

theorem swap (s : ℕ) :
    H s 0*((L s)^2 * Q (s+1) 0 + 4*L s) =
      4*(L s * Q (s+1) 0+4-64*X) := by
  have p := arm_form s 0 (between s 0)
  have a : L s = 2*C (u (strip s 0)) := by
    unfold L
    rw [strip]
    change C (2*u (strip s 0)) = _
    rw [map_mul,map_ofNat]
  rw [a]
  unfold PRel c z at p
  linear_combination 4*p

def num (t : ℕ) := 2*16^t*(strip (t+2) 0).1

theorem normalized (t : ℕ) : num t = col t 0 := by
  have hx : (2304:PS)*X ≠ 0 := mul_ne_zero (by
    intro e
    have a := congrArg (fun f : PS => constantCoeff f) e
    norm_num [map_ofNat] at a) PowerSeries.X_ne_zero
  have h := bridge reading (fun s => H s 0) L (fun s => Q (s+1) 0) W
    hx uniform_quad l_base (fun s => nz (h_good s 0))
    (fun s => nz (base_good (positive (s+1) 0).1))
    (fun s n => coeff_succ_C) wp shift swap t
  change 2*16^t*coeff 0 (C (strip (t+2) 0).1) = col t 0 at h
  rw [coeff_zero_C] at h
  exact h

/-- Normalized left edge at stage t+2 using the original side lengths N(t).
The sample row and diagonal numbers in the finite grid are one-based. -/
def numerator (N : ℕ → ℕ) (t : ℕ) :=
  2*16^t*(finiteGrid (N t) (t+2) (2*(t+2)-1) 1).1

def adequate (N : ℕ → ℕ) : Prop := ∀ t, 4*(t+2)-2 ≤ N t

theorem moments (N : ℕ → ℕ) (h : adequate N) (t : ℕ) :
    numerator N t = col t 0 := by
  rw [numerator,leftDiagonal _ _ (by omega) (h t)]
  exact normalized t

theorem finite_hankel (N : ℕ → ℕ) (h : adequate N) (n : ℕ) :
    (momentMatrix (numerator N) n).det = (9:ℚ)^(n*(n-1)/2) := by
  have e : numerator N = fun t => col t 0 := funext (moments N h)
  rw [e,hankel_det]

theorem printed_order (N : ℕ → ℕ) (h : adequate N) (j : ℕ) :
    (momentMatrix (numerator N) (j+1)).det = (9:ℚ)^(j*(j+1)/2) := by
  rw [finite_hankel N h,Nat.add_sub_cancel,Nat.mul_comm (j+1) j]

theorem printed_mismatch (N : ℕ → ℕ) (h : adequate N) :
    (momentMatrix (numerator N) 3).det = 729 ∧
      (momentMatrix (numerator N) 3).det ≠ (9:ℚ)^(2*(2-1)/2 : ℕ) := by
  rw [finite_hankel N h]; norm_num

theorem no_linear_recurrence (K : Type*) [Field K] [CharZero K]
    (N : ℕ → ℕ) (h : adequate N) (s d : ℕ) (a : ℕ → K) :
    ¬ (∀ n ≥ s, (numerator N (n+d) : K) =
        ∑ j ∈ range d, a j * (numerator N (n+j) : K)) := by
  have e : numerator N = fun t => col t 0 := funext (moments N h)
  rw [e]; exact no_eventual_cast K s d a

end
end TriGrid

/-!
# Scaling and the displayed three-by-three example
-/
namespace TriGrid
open HankelBridge

def natCol : ℕ → ℕ → ℕ
  | 0, j => if j = 0 then 1 else 0
  | t+1, 0 => 13*natCol t 0 + 3*natCol t 1
  | t+1, j+1 => 3*natCol t j + 10*natCol t (j+1) + 3*natCol t (j+2)

theorem integer_cols (t j : ℕ) : (natCol t j : ℚ) = col t j := by
  induction t generalizing j with
  | zero => simp [natCol,col]
  | succ t ih =>
    cases j with
    | zero => simp [natCol,col,action,ih]
    | succ j => simp [natCol,col,action,ih]

theorem col_pos (t : ℕ) : 0 < natCol t 0 := by
  induction t with
  | zero => simp [natCol]
  | succ t ih => rw [natCol]; omega

theorem scale_correct (t : ℕ) : (2:ℚ)*16^t = 2^(4*(t+2)-7) := by
  rw [show 4*(t+2)-7 = 1+4*t by omega,pow_add,pow_mul,pow_one]
  norm_num

/-- The normalization in Conjecture 13.1 gives a positive integer
for every stage s = t+2 and every adequate choice of grid sizes. -/
theorem scaled_integer (N : ℕ → ℕ) (h : adequate N) (t : ℕ) :
    ∃ m : ℕ, 0 < m ∧ numerator N t = m ∧
      (finiteGrid (N t) (t+2) (2*(t+2)-1) 1).1 = (m:ℚ) / 2^(4*(t+2)-7) := by
  have e := (moments N h t).trans (integer_cols t 0).symm
  refine ⟨natCol t 0,col_pos t,e,?_⟩
  rw [eq_div_iff (by positivity : (2:ℚ)^(4*(t+2)-7) ≠ 0),←scale_correct,mul_comm]
  exact e

theorem fifth (N : ℕ → ℕ) (h : adequate N) :
    (finiteGrid (N 3) 5 9 1).1 = 2521/8192 ∧ numerator N 3 = 2521 := by
  have e := moments N h 3
  rw [←integer_cols] at e
  have u : natCol 3 0 = 2521 := by decide
  rw [u] at e
  norm_num at e
  refine ⟨?_,e⟩
  unfold numerator at e
  norm_num at e
  linarith only [e]

/-- At j=2 the missing prime in the last entry of row two
makes no numerical difference. -/
theorem missing_prime (N : ℕ → ℕ) (h : adequate N) :
    (((finiteGrid (N 3) 5 9 1).1).num : ℚ) = numerator N 3 := by
  obtain ⟨a,b⟩ := fifth N h
  rw [a,b]; norm_num

end TriGrid

/-!
# Consequences in the original grid coordinates

A single initial grid suffices for every entry of the determinant. A
proposed recurrence also fails on a bounded window of row reductions.
-/
namespace TriGrid
open HankelBridge Finset

def leftValue (N : ℕ → ℕ) (t : ℕ) : ℚ :=
  (finiteGrid (N t) (t+2) (2*(t+2)-1) 1).1

theorem single_grid (m n : ℕ) (hm : 8*n-2 ≤ m) :
    (momentMatrix (numerator (fun _ => m)) n).det = (9:ℚ)^(n*(n-1)/2) := by
  let N (t : ℕ) := max m (4*(t+2)-2)
  have h : adequate N := fun _ => le_max_right _ _
  have e : momentMatrix (numerator (fun _ => m)) n = momentMatrix (numerator N) n := by
    apply Matrix.ext
    intro i j
    have hr : N (i.val+j.val) = m := max_eq_left (by omega)
    change numerator (fun _ => m) (i.val+j.val) = numerator N (i.val+j.val)
    unfold numerator
    rw [hr]
  rw [e,finite_hankel N h]

theorem concrete_failure :
    (momentMatrix (numerator (fun _ => 22)) 3).det = 729 ∧
      (momentMatrix (numerator (fun _ => 22)) 3).det ≠ (9:ℚ)^(2*(2-1)/2 : ℕ) := by
  rw [single_grid 22 3 (by decide)]
  norm_num

theorem fails_in_window (K : Type*) [Field K] [CharZero K]
    (N : ℕ → ℕ) (h : adequate N) (s d : ℕ) (a : ℕ → K) :
    ∃ n, s ≤ n ∧ n ≤ 2*s+d ∧ (numerator N (n+d) : K) ≠
        ∑ j ∈ range d, a j * (numerator N (n+j) : K) := by
  have e : numerator N = fun t => col t 0 := funext (moments N h)
  rw [e]; exact finite_obstruction K s d a

theorem value_cast (K : Type*) [Field K] [CharZero K] (N : ℕ → ℕ) (t : ℕ) :
    (numerator N t : K) = 2*16^t*(leftValue N t : K) := by
  change ((↑((2:ℚ)*16^t*leftValue N t)) : K) = _
  push_cast
  rfl

/-- Even the original sequence of resistances has no eventual constant
coefficient linear recurrence. The first index here is stage two. -/
theorem raw_failure (K : Type*) [Field K] [CharZero K]
    (N : ℕ → ℕ) (h : adequate N) (s d : ℕ) (a : ℕ → K) :
    ∃ n, s ≤ n ∧ n ≤ 2*s+d ∧ (leftValue N (n+d) : K) ≠
        ∑ j ∈ range d, a j * (leftValue N (n+j) : K) := by
  obtain ⟨n,hs,hd,b⟩ := fails_in_window K N h s d (fun j => 16^(d-j)*a j)
  refine ⟨n,hs,hd,?_⟩
  intro hr
  apply b
  rw [value_cast,hr,mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  have e : (16:K)^(n+d) = 16^(d-j)*16^(n+j) := by
    rw [←pow_add,show d-j+(n+j)=n+d by have := mem_range.mp hj; omega]
  rw [value_cast,e]; ring

end TriGrid
#print TriGrid.gridReduce
#print TriGrid.finiteGrid
#print TriGrid.step
#print TriGrid.strip
#print TriGrid.leftValue
#print TriGrid.adequate
#print TriGrid.numerator
#print HankelBridge.momentMatrix
#check TriGrid.forward
#check TriGrid.backward
#check TriGrid.uniform_quad
#check TriGrid.between
#check TriGrid.finiteInputs
#check TriGrid.finitePositive
#check TriGrid.finiteStrip
#check TriGrid.finiteLeft
#check TriGrid.finiteRight
#check TriGrid.leftDiagonal
#check HankelBridge.transfer
#check HankelBridge.quadraticToMoments
#check HankelBridge.bridge
#check HankelBridge.gram
#check HankelBridge.eliminate
#check HankelBridge.hankel
#check HankelBridge.hankel_det
#check HankelBridge.gauss_eq_det
#check HankelBridge.tail_independent
#check HankelBridge.no_eventual
#check HankelBridge.no_eventual_cast
#check HankelBridge.finite_obstruction
#check HankelBridge.normalized_results
#check TriGrid.normalized
#check TriGrid.finite_hankel
#check TriGrid.printed_order
#check TriGrid.printed_mismatch
#check TriGrid.no_linear_recurrence
#check TriGrid.scaled_integer
#check TriGrid.fifth
#check TriGrid.missing_prime
#check TriGrid.single_grid
#check TriGrid.concrete_failure
#check TriGrid.fails_in_window
#check TriGrid.raw_failure
#check TriGrid.columnLeft
#check TriGrid.columnRight
#check TriGrid.leftDiagonalValid
#check TriGrid.moments
#check TriGrid.scale_correct
#print axioms TriGrid.forward
#print axioms TriGrid.backward
#print axioms TriGrid.uniform_quad
#print axioms TriGrid.between
#print axioms TriGrid.finiteInputs
#print axioms TriGrid.finitePositive
#print axioms TriGrid.finiteStrip
#print axioms TriGrid.finiteLeft
#print axioms TriGrid.finiteRight
#print axioms TriGrid.leftDiagonal
#print axioms HankelBridge.transfer
#print axioms HankelBridge.quadraticToMoments
#print axioms HankelBridge.bridge
#print axioms HankelBridge.gram
#print axioms HankelBridge.eliminate
#print axioms HankelBridge.hankel
#print axioms HankelBridge.hankel_det
#print axioms HankelBridge.gauss_eq_det
#print axioms HankelBridge.tail_independent
#print axioms HankelBridge.no_eventual
#print axioms HankelBridge.no_eventual_cast
#print axioms HankelBridge.finite_obstruction
#print axioms HankelBridge.normalized_results
#print axioms TriGrid.normalized
#print axioms TriGrid.finite_hankel
#print axioms TriGrid.printed_order
#print axioms TriGrid.printed_mismatch
#print axioms TriGrid.no_linear_recurrence
#print axioms TriGrid.scaled_integer
#print axioms TriGrid.fifth
#print axioms TriGrid.missing_prime
#print axioms TriGrid.single_grid
#print axioms TriGrid.concrete_failure
#print axioms TriGrid.fails_in_window
#print axioms TriGrid.raw_failure
#print axioms TriGrid.columnLeft
#print axioms TriGrid.columnRight
#print axioms TriGrid.leftDiagonalValid
#print axioms TriGrid.moments
#print axioms TriGrid.scale_correct
