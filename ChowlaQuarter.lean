import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-
  Log-free quarter power bound for Chowla's cosine problem.
  Main result at the end: PhasePath.chowla_quarter.
  Proof uses the phase kernel of A. Shankar, arXiv:2611.11144v1,
  followed by a two-threshold argument and a translation estimate.
  AI-assisted research draft, 12 December 2026.
  Lean 4.33.1 / Mathlib v4.33.1. No local project imports.
-/

/-! ## 1. Thresholds and symmetrization -/

namespace PhasePath
noncomputable section

def e : ℝ := 1/3600
def L : ℝ := 1+6*e

def step (r : ℝ) : ℝ :=
  (if 1+e < r then 1 else 0) + (if 1-e ≤ r then 1 else 0)

def loss (r s : ℝ) : ℝ := (r-s)*(step r-step s)

theorem step_mono : Monotone step := by
  intro a b hab
  unfold step
  split_ifs <;> linarith

theorem loss_nonneg (r s : ℝ) : 0 ≤ loss r s := by
  unfold loss
  rcases le_total r s with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (step_mono h))
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (step_mono h))

theorem upper_cross {r s : ℝ} (hr : r ≤ 1+e) (hs : 1+3*e < s) :
    e*r ≤ loss r s := by
  unfold loss step e at *
  split_ifs <;> linarith

theorem lower_cross {r s : ℝ} (hr : 1-e ≤ r) (hs : s < 1-2*e) :
    e*r ≤ loss r s := by
  unfold loss step e at *
  split_ifs <;> linarith

/-- The middle point forces a crossing in one of the two time directions.
X,Z are C(x),C(z). The common product is q(x-z). -/
theorem force_cross {X Z r s u v : ℝ}
    (hz : 0 < Z) (gap : L*Z ≤ X)
    (hr : r ≤ 1+e) (hu : 1-e ≤ u) (same : s*Z = v*X) :
    (1+3*e < s ∧ e*r ≤ loss r s) ∨ (v < 1-2*e ∧ e*u ≤ loss u v) := by
  by_cases h : 1+3*e < s
  · exact Or.inl ⟨h, upper_cross hr h⟩
  have hv : v < 1-2*e := by
    by_contra! h'
    have hx : 0 ≤ X := by unfold L e at gap; linarith
    have h1 := mul_le_mul_of_nonneg_right (le_of_not_gt h) hz.le
    have h2 := mul_le_mul_of_nonneg_right h' hx
    unfold L e at *
    linarith
  exact Or.inr ⟨hv, lower_cross hu hv⟩

/-- Either two high events or two low events give the required gap. -/
theorem pair_gap {X Y Z : ℝ}
    (h : (L*Y ≤ X ∧ Z ≤ Y) ∨ (Y ≤ X ∧ L*Z ≤ Y)) :
    L*Z ≤ X := by
  unfold L e at *
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> linarith

/-- Finite symmetric-measure version of the symmetrization identity. -/
theorem symmetrize {ι : Type*} (I : Finset ι) (w : ι → ι → ℝ)
    (f : ι → ℝ) (hw : ∀ i j, w i j = w j i) :
    (∑ i ∈ I, ∑ j ∈ I, w i j * loss (f i) (f j)) =
    2 * (∑ i ∈ I, ∑ j ∈ I, w i j * f i * (step (f i)-step (f j))) := by
  let g := fun i j => w i j * f i * (step (f i)-step (f j))
  have aux (i j : ι) : w i j * loss (f i) (f j) = g i j + g j i := by
    unfold g loss
    rw [hw j i]
    ring
  simp_rw [aux, Finset.sum_add_distrib]
  rw [show (∑ i ∈ I, ∑ j ∈ I, g j i) = ∑ i ∈ I, ∑ j ∈ I, g i j from
        Finset.sum_comm, two_mul]

end
end PhasePath

/-! ## 2. Reversible paths and translation estimates -/

/- The finite two-threshold argument. Stationarity and reflection enter as
   identities of finite arrays. -/
open Finset
namespace PhasePath
noncomputable section
open Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]

def up (u v : ℝ) : ℝ := if u ≤ 1+e ∧ 1+3*e < v then 1 else 0
def dn (u v : ℝ) : ℝ := if 1-e ≤ u ∧ v < 1-2*e then 1 else 0

lemma cost (u v : ℝ) : e*u*(up u v + dn u v) ≤ loss u v := by
  unfold up dn
  split_ifs with h k k
  · unfold e at *; linarith [h.2,k.2]
  · simpa using upper_cross h.1 h.2
  · simpa using lower_cross k.1 k.2
  · simpa using loss_nonneg u v

def orient (high : Bool) (C X Y : ℝ) : Prop :=
  if high then L*Y ≤ X ∧ C ≤ Y else Y ≤ X ∧ L*C ≤ Y

def pass (high : Bool) (C R₀ R₁ : ℝ) (X Y : ℝ) : ℝ :=
  if R₀ ≤ 1+e ∧ 1-e ≤ R₁ ∧
    orient high C X Y then 1 else 0

def mark (high : Bool) (C : G → ℝ) (R : G → G → ℝ) (x y : G) :=
  pass high (C (y-x)) (R x y) (R (y-x) y) (C x) (C y)

omit [Fintype G] in
lemma pair_cross (high : Bool) (C : G → ℝ) (R : G → G → ℝ) (x y z : G)
    (hz : 0 < C z) (same : R x z*C z = R z x*C x) :
    mark high C R x y * mark high C R (y-z) y ≤
      up (R x y) (R x z) + dn (R z y) (R z x) := by
  unfold mark pass
  rw [sub_sub_cancel]
  have huv : 0 ≤ up (R x y) (R x z) := by unfold up; split <;> norm_num
  have hdv : 0 ≤ dn (R z y) (R z x) := by unfold dn; split <;> norm_num
  split <;> rename_i h
  · split <;> rename_i k
    · have gap : L*C z ≤ C x := by
        apply pair_gap (Y := C y)
        unfold orient at h k
        cases high <;> simp only [Bool.false_eq_true, if_false, if_true] at h k
        · exact Or.inr ⟨h.2.2.1,k.2.2.2⟩
        · exact Or.inl ⟨h.2.2.1,k.2.2.2⟩
      rcases force_cross hz gap h.1 k.2.1 same with a|a
      · have : up (R x y) (R x z) = 1 := if_pos ⟨h.1,a.1⟩
        linarith
      · have : dn (R z y) (R z x) = 1 := if_pos ⟨k.2.1,a.1⟩
        linarith
    · linarith
  · rw [zero_mul]; exact add_nonneg huv hdv

def tot (f : G → G → G → ℝ) : ℝ := ∑ i, ∑ j, ∑ k, f i j k

omit [AddCommGroup G] in
lemma flip (f : G → G → G → ℝ) :
    tot (fun i j k => f k j i) = tot f := by
  unfold tot
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

omit [AddCommGroup G] in
lemma mono3 (f g : G → G → G → ℝ) (h : ∀ i j k, f i j k ≤ g i j k) :
    tot f ≤ tot g :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => h i j k

def path (π : G → ℝ) (T : G → G → ℝ) (x y z : G) : ℝ := π y*T y x*T y z

def mass (π : G → ℝ) (T F : G → G → ℝ) : ℝ :=
  ∑ y, π y * (∑ x, T y x * F x y)

lemma paired_square (π : G → ℝ) (T F : G → G → ℝ)
    (hπ : ∀ y, 0 ≤ π y) (hn : ∑ y, π y = 1) (hr : ∀ y x, T y (y-x) = T y x) :
    mass π T F ^ 2 ≤
      tot (fun x y z => path π T x y z * (F x y * F (y-z) y)) := by
  let p := fun y => ∑ x, T y x * F x y
  have rs (y : G) : ∑ z, T y z * F (y-z) y = p y := by
    apply Fintype.sum_equiv (Equiv.subLeft y)
    intro z
    change _ = T y (y-z) * F (y-z) y
    rw [hr]
  have eq : tot (fun x y z => path π T x y z * (F x y * F (y-z) y)) =
      ∑ y, π y * (p y)^2 := by
    unfold tot
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [pow_two]
    conv_rhs => arg 2; arg 2; rw [← rs y]
    unfold p
    rw [← mul_assoc, mul_sum _ _ (π y), sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    unfold path
    ring
  rw [eq]
  let m := mass π T F
  have hv : 0 ≤ ∑ y, (π y*(p y)^2 - (2*m)*(π y*p y) + π y*m^2) := by
    apply sum_nonneg
    intro y _
    nlinarith [mul_nonneg (hπ y) (sq_nonneg (p y - m))]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hn] at hv
  change 0 ≤ (∑ y, π y*(p y)^2) - 2*m*m + 1*m^2 at hv
  change m^2 ≤ _
  linarith

/-- Twice the endpoint expectation difference; no TV assumption in this definition. -/
def testCost (π : G → ℝ) (T R : G → G → ℝ) :=
  2 * tot (fun x y z => path π T x y z * (step (R x y) - step (R x z)))

/-- Integrated two-threshold estimate, with path normalization written out.
    W is the mass of the symmetric base measure multiplied by Z/C(x).
    mark uses only the two required ratio tests; it need not require every
    point to be good. This enlarges the original event. -/
theorem finite_pair (π C : G → ℝ) (T R : G → G → ℝ) (W : G → G → G → ℝ)
    (hπ : ∀ y, 0 ≤ π y) (hn : ∑ y, π y = 1) (hC : ∀ x, 0 < C x)
    (hr : ∀ y x, T y (y-x) = T y x) (hT : ∀ x y, 0 ≤ T x y)
    (hW : ∀ x y z, 0 ≤ W x y z) (hs : ∀ x y z, W x y z = W x z y)
    (hp : ∀ x y z, W x y z * R x y = path π T x y z)
    (hR : ∀ x z, R x z*C z = R z x*C x) (high : Bool) :
    e * mass π T (mark high C R) ^ 2 ≤ testCost π T R := by
  let F := mark high C R
  let U := fun x y z => path π T x y z * up (R x y) (R x z)
  let D := fun x y z => path π T x y z * dn (R x y) (R x z)
  have hw : ∀ x y z, 0 ≤ path π T x y z := by
    intro x y z
    exact mul_nonneg (mul_nonneg (hπ y) (hT y x)) (hT y z)
  have h1 : mass π T F ^ 2 ≤ tot U + tot D := by
    refine (paired_square π T F hπ hn hr).trans ?_
    rw [← flip D]
    have ha : tot U + tot (fun i j k => D k j i) =
        tot (fun x y z => U x y z + D z y x) := by simp only [tot,sum_add_distrib]
    rw [ha]
    apply mono3
    intro x y z
    have hh := mul_le_mul_of_nonneg_left (pair_cross high C R x y z (hC z) (hR x z)) (hw x y z)
    have rev : path π T z y x = path π T x y z := by unfold path; ring
    unfold U D
    rw [rev, ← mul_add]
    exact hh
  have h2 : e*(tot U+tot D) ≤ tot (fun x y z => W x y z * loss (R x y) (R x z)) := by
    have ha : e*(tot U+tot D) = tot (fun x y z => e*(U x y z + D x y z)) := by
      simp only [tot, mul_add, mul_sum, sum_add_distrib]
    rw [ha]
    apply mono3
    intro x y z
    unfold U D
    rw [← mul_add, ← hp x y z]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
      (cost (R x y) (R x z)) (hW x y z))
  have h3 : tot (fun x y z => W x y z * loss (R x y) (R x z)) = testCost π T R := by
    unfold testCost tot
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    have h := symmetrize univ (W x) (R x) (hs x)
    simp_rw [hp] at h
    exact h
  have he : 0 ≤ e := by unfold e; norm_num
  exact (mul_le_mul_of_nonneg_left h1 he).trans (h2.trans h3.le)

/-- The adjacent minus endpoint marginal, as a signed mass. -/
def diff (π : G → ℝ) (T : G → G → ℝ) (x y : G) :=
   (∑ z, path π T x y z) - (∑ z, path π T x z y)

def distTV (π : G → ℝ) (T : G → G → ℝ) :=
    (∑ x, ∑ y, |diff π T x y|) / 2

omit [AddCommGroup G] in
theorem endpoint (π : G → ℝ) (T R : G → G → ℝ) :
    testCost π T R ≤ 4 * distTV π T := by
  have eq : testCost π T R = 2 * ∑ x, ∑ y, diff π T x y * (step (R x y)-1) := by
    unfold testCost tot
    congr 1
    apply sum_congr rfl
    intro x _
    have mid (y z : G) :
        path π T x y z * (step (R x y)-step (R x z)) =
        path π T x y z * (step (R x y)-1) - path π T x y z * (step (R x z)-1) := by ring
    simp only [mid, diff, sub_mul, sum_mul, sum_sub_distrib]
    congr 1
    exact sum_comm
  have le : (∑ x, ∑ y, diff π T x y * (step (R x y)-1)) ≤
      ∑ x, ∑ y, |diff π T x y| := by
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    have h := le_abs_self (diff π T x y)
    have k := neg_le_abs (diff π T x y)
    unfold step
    split_ifs <;> linarith
  rw [eq]
  unfold distTV
  linarith

/-- Counting-measure normalization: q and C here equal the Haar densities
    in the paper divided by the group order, so height ratios are unchanged. -/
def cv (q : G → ℝ) (x : G) := ∑ y, q y * q (x-y)
def normZ (q : G → ℝ) := ∑ x, q x * cv q x
def stat (q : G → ℝ) (x : G) := q x * cv q x / normZ q
def row (q : G → ℝ) (x y : G) := q y * q (x-y) / cv q x
def ratio (q : G → ℝ) (x y : G) := q (x-y) / cv q y

theorem from_density (q : G → ℝ) (hq : ∀ x, 0 < q x) (he : ∀ x, q (-x) = q x)
    (high : Bool) :
    e * mass (stat q) (row q) (mark high (cv q) (ratio q)) ^ 2 ≤
        4 * distTV (stat q) (row q) := by
  have hc (x : G) : 0 < cv q x := by
    apply sum_pos (fun i _ => mul_pos (hq i) (hq _))
    exact univ_nonempty
  have hn : 0 < normZ q := by
    apply sum_pos (fun i _ => mul_pos (hq i) (hc i))
    exact univ_nonempty
  have hsub (x y : G) : q (x-y) = q (y-x) := by
    rw [← he (x-y),neg_sub]
  let W := fun x y z => q x * q y * q z * q (y-z) / normZ q
  refine le_trans (finite_pair (stat q) (cv q) (row q) (ratio q) W ?_ ?_ hc ?_ ?_ ?_ ?_ ?_ ?_ high)
    (endpoint _ _ _)
  · intro x
    exact (div_pos (mul_pos (hq x) (hc x)) hn).le
  · unfold stat
    rw [← sum_div]
    exact div_self hn.ne'
  · intro y x
    unfold row
    rw [sub_sub_cancel, mul_comm]
  · intro x y
    exact (div_pos (mul_pos (hq y) (hq _)) (hc x)).le
  · intro x y z
    exact (div_pos (mul_pos (mul_pos (mul_pos (hq x) (hq y)) (hq z)) (hq _)) hn).le
  · intro x y z
    unfold W
    rw [hsub y z]
    ring
  · intro x y z
    unfold W path stat row ratio
    rw [hsub x y]
    have hh := (hc y).ne'
    field_simp
  · intro x z
    unfold ratio
    rw [div_mul_cancel₀ _ (hc z).ne',div_mul_cancel₀ _ (hc x).ne', hsub x z]

/-- Direct bound for the two-step defect, using only C = q + b and b ≥ 0.
    The hypotheses do not include an estimate for the endpoint law. -/
theorem defect_const (q : G → ℝ) (hq : ∀ x, 0 < q x) (he : ∀ x, q (-x) = q x)
    (b : ℝ) (hb : 0 ≤ b) (hcq : ∀ x, cv q x = q x + b) :
    distTV (stat q) (row q) ≤ b * (∑ i, q i)^2 / normZ q := by
  have hc (x : G) : 0 < cv q x := by rw [hcq]; exact add_pos_of_pos_of_nonneg (hq x) hb
  have hn : 0 < normZ q := by
    apply sum_pos (fun i _ => mul_pos (hq i) (hc i))
    exact univ_nonempty
  have hsub (x y : G) : q (x-y) = q (y-x) := by
    rw [← he (x-y),neg_sub]
  have hsum (x : G) : ∑ z, row q x z = 1 := by
    unfold row
    rw [← sum_div]
    refine Eq.trans ?_ (div_self (hc x).ne')
    rfl
  have adj (x y : G) : (∑ z, path (stat q) (row q) x y z) =
      q x*q y/normZ q * q (x-y) := by
    unfold path
    rw [← mul_sum,hsum,mul_one]
    unfold stat row
    rw [hsub x y]
    have hp := hc y
    field_simp
  have two (x y : G) : (∑ z, path (stat q) (row q) x z y) ≤
      q x*q y/normZ q * cv q (x-y) := by
    have hcv : cv q (x-y) = ∑ z, q (z-x)*q (z-y) := by
      unfold cv
      apply Fintype.sum_equiv (Equiv.subLeft x)
      intro z
      change _ = q (x-z-x) * q (x-z-y)
      rw [show x-z-x = -z by abel, he, show x-z-y = x-y-z by abel]
    rw [hcv,mul_sum]
    apply sum_le_sum
    intro z _
    unfold path stat row
    have hz : q z ≤ cv q z := by rw [hcq]; linarith
    have hp := hc z
    field_simp
    gcongr
    all_goals exact (hq _).le
  have each (x y : G) :
      |diff (stat q) (row q) x y| ≤
      diff (stat q) (row q) x y + 2 * (q x*q y/normZ q * b) := by
    have hpos : 0 ≤ q x*q y/normZ q * b :=
      mul_nonneg (div_nonneg (mul_pos (hq x) (hq y)).le hn.le) hb
    have h := two x y
    rw [hcq, mul_add] at h
    unfold diff
    rw [adj]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have zero : ∑ x, ∑ y, diff (stat q) (row q) x y = 0 := by
    apply sum_eq_zero
    intro x _
    unfold diff
    rw [sum_sub_distrib, sub_eq_zero]
    exact sum_comm
  have est := sum_le_sum (s := univ) (fun x _ =>
      sum_le_sum (s := univ) (fun y _ => each x y))
  simp only [sum_add_distrib, zero, zero_add, ← mul_sum, ← sum_mul, ← sum_div] at est
  unfold distTV
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply est.trans
  apply le_of_eq
  ring

/-- Main local certificate, valid on any finite abelian group. -/
theorem kernel_pair (q : G → ℝ) (hq : ∀ x, 0 < q x) (he : ∀ x, q (-x) = q x)
    (b : ℝ) (hb : 0 ≤ b) (hcq : ∀ x, cv q x = q x + b) (high : Bool) :
    e * mass (stat q) (row q) (mark high (cv q) (ratio q)) ^ 2 ≤
        4 * (b * (∑ i, q i)^2 / normZ q) :=
  (from_density q hq he high).trans
    (mul_le_mul_of_nonneg_left (defect_const q hq he b hb hcq) (by norm_num))

/-- Unhalved translation distance (twice TV). -/
def shiftD (μ : G → ℝ) (t : G) : ℝ := ∑ y, |μ (y+t) - μ y|

lemma shift_sum (f : G → ℝ) (t : G) : ∑ y, f (y+t) = ∑ y, f y :=
  Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

lemma shift_nonneg (μ : G → ℝ) (t : G) : 0 ≤ shiftD μ t :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma shift_triangle (μ : G → ℝ) (t u : G) :
    shiftD μ t ≤ shiftD μ (u+t) + shiftD μ u := by
  unfold shiftD
  rw [← shift_sum (fun y => |μ (y+t) - μ y|) u, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  rw [add_assoc]
  rw [abs_sub_comm (μ (y+u)) (μ y)]
  exact abs_sub_le (μ (y+(u+t))) (μ y) (μ (y+u))

lemma shift_symm (μ : G → ℝ) (t : G) : shiftD μ (-t) = shiftD μ t := by
  unfold shiftD
  rw [← shift_sum (fun y => |μ (y + -t) - μ y|) t]
  simp only [add_neg_cancel_right, abs_sub_comm (μ _) (μ (_+t))]

/-- Small mean displacement forces a gap in the range of the translation distance. -/
theorem shift_gap (μ : G → ℝ) (x : G) (hm : ∀ y, 0 ≤ μ y)
    (hn : ∑ y, μ y = 1)
    (ha : ∑ y, μ y * shiftD μ (y-x) < 1/20) (t : G) :
    shiftD μ t < 1/5 ∨ 9/5 < shiftD μ t := by
  let f := fun y => μ y * shiftD μ (y-x)
  have pp (y : G) :
      (μ y + μ (y+t) - |μ (y+t)-μ y|)*shiftD μ t ≤ 2*(f y + f (y+t)) := by
    have m1 := shift_triangle μ t (y-x)
    rw [show y-x+t=y+t-x by abel] at m1
    have m2 := shift_nonneg μ (y-x)
    have m3 := shift_nonneg μ (y+t-x)
    unfold f
    rcases le_total (μ y) (μ (y+t)) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith [mul_le_mul_of_nonneg_left m1 (hm y),
        mul_le_mul_of_nonneg_right h m3]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith [mul_le_mul_of_nonneg_left m1 (hm (y+t)),
        mul_le_mul_of_nonneg_right h m2]
  have b := sum_le_sum (s := univ) (fun y _ => pp y)
  rw [← sum_mul, sum_sub_distrib, sum_add_distrib, shift_sum μ t, hn,
    ← mul_sum, sum_add_distrib, shift_sum f t] at b
  change (1+1-shiftD μ t)*shiftD μ t ≤ 2*((∑ y, f y)+(∑ y, f y)) at b
  change ∑ y, f y < 1/20 at ha
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]

lemma shift_add (μ : G → ℝ) (t u : G) :
    shiftD μ (u+t) ≤ shiftD μ t + shiftD μ u := by
  have h := shift_triangle μ (u+t) (-u)
  rwa [neg_add_cancel_left, shift_symm] at h

/-- A row close on average to reflection-invariant rows has small mean displacement. -/
theorem reflect_shift (T : G → G → ℝ) (hr : ∀ y x, T y (y-x) = T y x)
    (x y : G) : shiftD (T x) (y-x) ≤ 2 * ∑ z, |T x z - T y z| := by
  let f := fun z => |T x z - T y z|
  have ref : ∑ z, f (y-z) = ∑ z, f z :=
    Fintype.sum_equiv (Equiv.subLeft y) _ _ (fun _ => rfl)
  have lhs : shiftD (T x) (y-x) = ∑ z, |T x (y-z) - T x z| := by
    unfold shiftD
    symm
    apply Fintype.sum_equiv (Equiv.subLeft x)
    intro z
    change _ = |T x (x-z+(y-x)) - T x (x-z)|
    rw [show x-z+(y-x)=y-z by abel, hr]
  rw [lhs, two_mul]
  change _ ≤ (∑ z, f z) + (∑ z, f z)
  conv_rhs => arg 1; rw [← ref]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro z _
  unfold f
  rw [hr y z, abs_sub_comm (T x z)]
  exact abs_sub_le (T x (y-z)) (T y z) (T x z)

/-- Every nonzero element generates the group, as in prime order. -/
theorem all_shifts (gen : ∀ t : G, t ≠ 0 → ∀ g : G, ∃ n : ℕ, n • t = g)
    (μ : G → ℝ) (x : G) (hm : ∀ y, 0 ≤ μ y)
    (hn : ∑ y, μ y = 1) (atom : μ x ≤ 1/2)
    (ha : ∑ y, μ y * shiftD μ (y-x) < 1/20) :
    ∀ t, shiftD μ t < 1/5 := by
  have h0 : shiftD μ 0 = 0 := by simp [shiftD]
  have ex : ∃ y, y ≠ x ∧ shiftD μ (y-x) < 1/5 := by
    by_contra! hyp
    have h : ∑ y, (μ y * (1/5) - (if x = y then μ y * (1/5) else 0)) ≤
        ∑ y, μ y * shiftD μ (y-x) := by
      apply sum_le_sum
      intro y _
      by_cases hy : x = y
      · subst y; simp [h0]
      · rw [if_neg hy,sub_zero]
        exact mul_le_mul_of_nonneg_left (hyp y (Ne.symm hy)) (hm y)
    rw [sum_sub_distrib,← sum_mul,hn,sum_ite_eq,if_pos (mem_univ _)] at h
    linarith
  obtain ⟨y,hy,hh⟩ := ex
  intro t
  obtain ⟨n,rfl⟩ := gen (y-x) (sub_ne_zero.mpr hy) t
  induction n with
  | zero => rw [zero_smul,h0]; norm_num
  | succ n ih =>
    rw [succ_nsmul]
    rcases shift_gap μ x hm hn ha (n • (y-x) + (y-x)) with h|h
    · exact h
    · linarith [shift_add μ (y-x) (n • (y-x))]

/-- Good set test. If one row puts almost all its mass at densities at
    least 10 times uniform, and has no large central atom, it cannot be
    close on average to rows with the stated reflection symmetry. -/
theorem row_exclusion (gen : ∀ t : G, t ≠ 0 → ∀ g : G, ∃ n : ℕ, n • t = g)
    (T : G → G → ℝ) (hr : ∀ y x, T y (y-x) = T y x)
    (x : G) (hm : ∀ y, 0 ≤ T x y) (hn : ∑ y, T x y = 1) (atom : T x x ≤ 1/2)
    (ha : ∑ y, T x y * (∑ z, |T x z - T y z|) < 1/40)
    (S : Finset G) (high : ∀ y ∈ S, 10 ≤ (Fintype.card G : ℝ) * T x y)
    (large : 9/10 ≤ ∑ y ∈ S, T x y) : False := by
  have hav : ∑ y, T x y * shiftD (T x) (y-x) < 1/20 := by
    have hh := sum_le_sum (s := univ) (fun y _ =>
      mul_le_mul_of_nonneg_left (reflect_shift T hr x y) (hm y))
    have swap (a b : ℝ) : a*(2*b) = 2*(a*b) := by ring
    simp_rw [swap] at hh
    rw [← mul_sum] at hh
    linarith
  have sh := all_shifts gen (T x) x hm hn atom hav
  have small : ∑ y ∈ S, T x y ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun y _ _ => hm y)).trans hn.le
  have card := sum_le_sum high
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at card
  have cnt : (S.card : ℝ) * 10 ≤ (Fintype.card G : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) (Fintype.card G))]
  have tr (t : G) : 7/10 ≤ ∑ y ∈ S, T x (y+t) := by
    have h : ∑ y ∈ S, (T x y - T x (y+t)) ≤ shiftD (T x) t := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
        (fun y _ _ => abs_nonneg (T x (y+t) - T x y)))
      exact sum_le_sum fun y _ => by rw [abs_sub_comm]; exact le_abs_self _
    rw [sum_sub_distrib] at h
    linarith [sh t]
  have ct (y : G) : ∑ t, T x (y+t) = 1 := by
    simp_rw [add_comm y]
    rw [shift_sum,hn]
  have total := sum_le_sum (s := univ) (fun t _ => tr t)
  rw [sum_const, nsmul_eq_mul, card_univ, sum_comm] at total
  simp_rw [ct] at total
  rw [sum_const, nsmul_eq_mul] at total
  have pos : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  linarith

/-- Prime order discharges the generator hypothesis of row_exclusion. -/
theorem prime_gen (p : ℕ) [Fact p.Prime] (t : ZMod p) (ht : t ≠ 0) (g : ZMod p) :
    ∃ n : ℕ, n • t = g := by
  refine ⟨(g/t).val, ?_⟩
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val,div_mul_cancel₀ _ ht]

end
end PhasePath

/-! ## 3. Height comparison and row selection -/

open Finset
namespace PhasePath
noncomputable section
open Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- All sums in this file use counting measure. -/
structure Law (G : Type*) [Fintype G] [AddCommGroup G] where
  q : G → ℝ
  b : ℝ
  pos : ∀ x, 0 < q x
  even : ∀ x, q (-x) = q x
  b0 : 0 ≤ b
  eq : ∀ x, cv q x = q x + b

namespace Law
variable (a : Law G)
abbrev C := cv a.q
abbrev Z := normZ a.q
abbrev T := row a.q
abbrev P := stat a.q
def J (x y : G) := a.P x * a.T x y
def avg (f : G → G → ℝ) := ∑ x, ∑ y, a.J x y * f x y
def B := ∑ x, a.q x
def d := a.b*a.B^2/a.Z
def alpha := a.b*a.B/a.Z
def mp (k : Bool) := mass a.P a.T (mark k a.C (ratio a.q))

lemma cp (x : G) : 0 < a.C x := by
  unfold C
  rw [a.eq]
  exact add_pos_of_pos_of_nonneg (a.pos _) a.b0
lemma zp : 0 < a.Z :=
  sum_pos (fun i _ => mul_pos (a.pos i) (a.cp i)) univ_nonempty
lemma pp (x : G) : 0 ≤ a.P x := (div_pos (mul_pos (a.pos x) (a.cp x)) a.zp).le
lemma tp (x y : G) : 0 ≤ a.T x y := (div_pos (mul_pos (a.pos y) (a.pos _)) (a.cp x)).le
lemma jp (x y : G) : 0 ≤ a.J x y := mul_nonneg (a.pp x) (a.tp x y)
lemma pn : ∑ x, a.P x = 1 := by
  unfold P stat
  rw [← sum_div]
  exact div_self a.zp.ne'
lemma tn (x : G) : ∑ y, a.T x y = 1 := by
  unfold T row
  rw [← sum_div]
  exact div_self (a.cp x).ne'
lemma jn (x : G) : ∑ y, a.J x y = a.P x := by
  unfold J
  rw [← mul_sum,a.tn,mul_one]
lemma sub (x y : G) : a.q (x-y) = a.q (y-x) := by rw [← a.even (x-y),neg_sub]
lemma subc (x y : G) : a.C (x-y) = a.C (y-x) := by
  unfold C
  rw [a.eq,a.eq,a.sub]
lemma reflect (x y : G) : a.T x (x-y) = a.T x y := by
  unfold T row
  rw [sub_sub_cancel, mul_comm]
lemma symm (x y : G) : a.J x y = a.J y x := by
  unfold J P stat T row
  rw [a.sub x y]
  have hx : 0 < cv a.q x := a.cp _
  have hy : 0 < cv a.q y := a.cp _
  have hz : 0 < normZ a.q := a.zp
  field_simp

lemma av_swap (f : G → G → ℝ) : a.avg (fun x y => f y x) = a.avg f := by
  unfold avg
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [a.symm x y]
lemma av_ref (f : G → G → ℝ) : a.avg (fun x y => f x (x-y)) = a.avg f := by
  unfold avg
  apply sum_congr rfl
  intro x _
  apply Fintype.sum_equiv (Equiv.subLeft x)
  intro y
  change a.J x y * f x (x-y) = a.J x (x-y) * f x (x-y)
  rw [J,J,a.reflect]
lemma av_add (f g : G → G → ℝ) :
    a.avg (fun x y => f x y + g x y) = a.avg f + a.avg g := by
  simp only [avg,mul_add,sum_add_distrib]
lemma av_le (f g : G → G → ℝ) (h : ∀ x y, f x y ≤ g x y) : a.avg f ≤ a.avg g :=
  sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h x y) (a.jp x y)
lemma av_mark (k : Bool) : a.avg (mark k a.C (ratio a.q)) = a.mp k := by
  rw [← a.av_swap]
  simp only [avg,J,mp,mass,mul_sum,mul_assoc]

def tri (f : ℝ → ℝ → ℝ → ℝ) := a.avg (fun x y => f (a.C x) (a.C y) (a.C (x-y)))
lemma sw (f : ℝ → ℝ → ℝ → ℝ) : a.tri (fun x y z => f y x z) = a.tri f := by
  unfold tri
  conv_rhs => rw [← a.av_swap]
  exact congrArg a.avg (by funext x y; rw [a.subc x y])
lemma rf (f : ℝ → ℝ → ℝ → ℝ) : a.tri (fun x y z => f x z y) = a.tri f := by
  unfold tri
  conv_rhs => rw [← a.av_ref]
  simp only [sub_sub_cancel]
lemma tr_add (f g : ℝ → ℝ → ℝ → ℝ) :
    a.tri (fun x y z => f x y z + g x y z) = a.tri f + a.tri g := by
  unfold tri
  rw [a.av_add]

/-- Charge a sorted wide triple or an insufficient height in the first slot. -/
def fee (b X Y V : ℝ) : ℝ :=
  if e*X < b ∨ (Y ≤ X ∧ V ≤ Y ∧ (L*Y ≤ X ∨ L*V ≤ Y)) then 1 else 0
lemma fee_nn (b X Y V : ℝ) : 0 ≤ fee b X Y V := by unfold fee; split <;> norm_num
def allFee (b X Y V : ℝ) :=
  fee b X Y V + fee b X V Y + fee b Y X V + fee b Y V X + fee b V X Y + fee b V Y X

lemma allFee_avg :
    a.tri (allFee a.b) = 6 * a.tri (fee a.b) := by
  let f := fee a.b
  have t1 := a.rf f
  have t2 := a.sw f
  have t3 := a.sw (fun x y z => f x z y)
  have t4 := a.rf (fun x y z => f y x z)
  have t5 := a.sw (fun x y z => f z x y)
  have h (u v : ℝ → ℝ → ℝ → ℝ) := a.tr_add u v
  change a.tri (fun x y z => f x y z + f x z y + f y x z + f y z x + f z x y + f z y x) = 6 * a.tri f
  simp only [h]
  linarith

lemma no_fee {b X Y V : ℝ} (h : fee b X Y V < 1) :
    b ≤ e*X ∧ (Y ≤ X → V ≤ Y → X ≤ L*Y ∧ Y ≤ L*V) := by
  unfold fee at h
  split at h
  · linarith
  · rename_i hn
    refine ⟨le_of_not_gt (fun r => hn (.inl r)), ?_⟩
    intro u v
    exact ⟨le_of_not_gt (fun r => hn (.inr ⟨u,v,.inl r.le⟩)),
           le_of_not_gt (fun r => hn (.inr ⟨u,v,.inr r.le⟩))⟩

lemma comparable {b X Y V : ℝ} (hy : 0 < Y) (h : fee b X Y V < 1)
    (k : fee b X V Y < 1) (l : fee b V X Y < 1) : X ≤ L^2*Y := by
  by_cases u : X ≤ Y
  · unfold L e
    linarith
  have uy := (not_le.mp u).le
  rcases le_total V Y with v|v
  · have r := (no_fee h).2 uy v
    unfold L e at *
    linarith
  rcases le_total V X with w|w
  · have r := (no_fee k).2 w v
    unfold L e at *
    linarith
  · have r := (no_fee l).2 w uy
    unfold L e at *
    linarith

def nice (b X Y V : ℝ) : Prop :=
  9963/10000*X ≤ Y-b ∧ 9963/10000*X ≤ V-b ∧ V-b ≤ 10034/10000*X
def bad (b X Y V : ℝ) : ℝ := if nice b X Y V then 0 else 1
lemma bad_le {b X Y V : ℝ} (hb : 0 ≤ b) (hx : 0 < X) (hy : 0 < Y) (hv : 0 < V) :
    bad b X Y V ≤ allFee b X Y V := by
  have a1 := fee_nn b X Y V
  have a2 := fee_nn b X V Y
  have a3 := fee_nn b Y X V
  have a4 := fee_nn b Y V X
  have a5 := fee_nn b V X Y
  have a6 := fee_nn b V Y X
  unfold allFee bad
  split
  · linarith
  rename_i hn
  by_contra! h
  have f1 : fee b X Y V < 1 := by linarith
  have f2 : fee b X V Y < 1 := by linarith
  have f3 : fee b Y X V < 1 := by linarith
  have f4 : fee b Y V X < 1 := by linarith
  have f5 : fee b V X Y < 1 := by linarith
  have f6 : fee b V Y X < 1 := by linarith
  have c1 := comparable hy f1 f2 f5
  have c2 := comparable hv f2 f1 f3
  have c3 := comparable hx f5 f6 f4
  have t1 := (no_fee f3).1
  have t2 := (no_fee f5).1
  apply hn
  unfold L e at c1 c2 c3 t1 t2
  exact ⟨by linarith, by linarith, by linarith⟩

lemma mark_nn (k : Bool) (x y : G) : 0 ≤ mark k a.C (ratio a.q) x y := by
  unfold mark pass
  split <;> norm_num
lemma fee_le (x y : G) :
    fee a.b (a.C x) (a.C y) (a.C (x-y)) ≤
    3600*a.b/a.C x + mark true a.C (ratio a.q) x y + mark false a.C (ratio a.q) x y := by
  have hp := a.cp x
  have he : 0 ≤ 3600*a.b/a.C x := div_nonneg (mul_nonneg (by norm_num) a.b0) hp.le
  have m := a.mark_nn true x y
  have n := a.mark_nn false x y
  unfold fee
  split
  · rename_i h
    by_cases hh : e*a.C x < a.b
    · have h1 : 1 ≤ 3600*a.b/a.C x := by
        apply (le_div_iff₀ hp).mpr
        unfold e at hh
        linarith
      linarith
    obtain ⟨hy,hv,hk⟩ := h.resolve_left hh
    have p : ratio a.q x y ≤ 1+e := by
      apply (div_le_iff₀ (a.cp y)).mpr
      have ex : a.C (x-y) = a.q (x-y) + a.b := a.eq _
      have b0 := a.b0
      have cp := a.cp y
      unfold e
      linarith
    have r : 1-e ≤ ratio a.q (y-x) y := by
      unfold ratio
      rw [show y-x-y = -x by abel, a.even]
      apply (le_div_iff₀ (a.cp y)).mpr
      have ex : a.C x = a.q x + a.b := a.eq _
      unfold e at *
      linarith
    rcases hk with h1 | h2
    · have ht : mark true a.C (ratio a.q) x y = 1 := by
        unfold mark pass
        apply if_pos
        exact ⟨p,r,h1,by rw [a.subc y x]; exact hv⟩
      linarith
    · have ht : mark false a.C (ratio a.q) x y = 1 := by
        unfold mark pass
        apply if_pos
        exact ⟨p,r,hy,by rw [a.subc y x]; exact h2⟩
      linarith
  · linarith

lemma fee_bound : a.tri (fee a.b) ≤ 3600*a.alpha + a.mp true + a.mp false := by
  have h : a.avg (fun x _ => 3600*a.b/a.C x) = 3600*a.alpha := by
    simp only [avg, ← sum_mul,a.jn]
    unfold alpha B
    rw [mul_sum, sum_div, mul_sum]
    apply sum_congr rfl
    intro x _
    have cp : 0 < cv a.q x := a.cp x
    have zp : 0 < normZ a.q := a.zp
    unfold P stat C Z
    field_simp

  unfold tri
  refine (a.av_le _ _ a.fee_le).trans ?_
  rw [a.av_add,a.av_add,a.av_mark,a.av_mark,h]

def fail (x y : G) := bad a.b (a.C x) (a.C y) (a.C (x-y))
def beta := a.avg a.fail
lemma fail_range (x y : G) : 0 ≤ a.fail x y ∧ a.fail x y ≤ 1 := by
  unfold fail bad
  split <;> norm_num

lemma beta_bound (hd : a.d ≤ 1/10^12) (ha : a.alpha ≤ 1/10^12) :
    a.beta ≤ 145/100000 := by
  have k (s : Bool) : a.mp s ≤ 3/25000 := by
    have h : e*a.mp s^2 ≤ 4*a.d := kernel_pair a.q a.pos a.even a.b a.b0 a.eq s
    unfold e at h
    by_contra! h'
    nlinarith [sq_nonneg (a.mp s-3/25000)]
  have w : a.beta ≤ a.tri (allFee a.b) :=
    a.av_le _ _ (fun x y => bad_le a.b0 (a.cp x) (a.cp y) (a.cp (x-y)))
  rw [a.allFee_avg] at w
  linarith [a.fee_bound, k true,k false]

/-- In counting normalization the conjugate pair kernel R is bounded by
    constants on both good edges. -/
lemma nice_ratio (x y : G)
    (h : nice a.b (a.C x) (a.C y) (a.C (x-y))) :
    9963/10000 * a.q y ≤ a.T x y ∧ a.T x y ≤ 10034/10000 * a.q y := by
  have ex : a.C (x-y) = a.q (x-y) + a.b := a.eq _
  have low : 9963/10000*a.C x ≤ a.q (x-y) := by linarith [h.2.1]
  have hi : a.q (x-y) ≤ 10034/10000*a.C x := by linarith [h.2.2]
  constructor
  · apply (le_div_iff₀ (a.cp x)).mpr
    linarith only [mul_le_mul_of_nonneg_left low (a.pos y).le]
  · apply (div_le_iff₀ (a.cp x)).mpr
    linarith only [mul_le_mul_of_nonneg_left hi (a.pos y).le]

lemma compare (x y z : G) :
    |a.T x z - a.T y z| ≤ a.T y z - a.T x z +
      2*(a.T x z * a.fail x z + a.T x z * a.fail y z + 9/1250*a.T x z) := by
  have hx := a.tp x z
  have hy := a.tp y z
  have l := mul_nonneg hx (a.fail_range x z).1
  have r := mul_nonneg hx (a.fail_range y z).1
  refine abs_le.mpr ⟨by linarith,?_⟩
  by_cases h : nice a.b (a.C x) (a.C z) (a.C (x-z))
  · by_cases k : nice a.b (a.C y) (a.C z) (a.C (y-z))
    · linarith [(a.nice_ratio x z h).2,(a.nice_ratio y z k).1,a.pos z]
    · have f : a.fail y z = 1 := if_neg k
      rw [f]
      linarith
  · have f : a.fail x z = 1 := if_neg h
    rw [f]
    linarith

def cross (x y : G) := ∑ z, a.T x z * a.fail y z
def gap (x y : G) := ∑ z, |a.T x z - a.T y z|
lemma gap_le (x y : G) : a.gap x y ≤ 2*(a.cross x x + a.cross x y + 9/1250) := by
  have h := sum_le_sum (s := univ) (fun z _ => a.compare x y z)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_add_distrib,
    sum_add_distrib, ← mul_sum _ _ (9/1250), a.tn, a.tn] at h
  unfold gap cross
  linarith

lemma cross_diag : a.avg (fun x _ => a.cross x x) = a.beta := by
  simp only [avg, ← sum_mul,a.jn]
  simp only [cross,beta,avg,J,mul_sum,mul_assoc]

lemma cross_end : a.avg a.cross ≤ a.beta + 2*a.d := by
  have adj (y z : G) : ∑ x, path a.P a.T y z x = a.J y z := by
    unfold path
    rw [← mul_sum,a.tn,mul_one]
    exact a.symm z y
  have eq : a.avg a.cross =
      ∑ y, ∑ z, (a.J y z - diff a.P a.T y z) * a.fail y z := by
    unfold avg cross
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    simp only [diff,adj,sub_sub_cancel,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    apply sum_congr rfl
    intro x _
    unfold J path
    ring
  have hh (y z : G) : (a.J y z - diff a.P a.T y z) * a.fail y z ≤
      a.J y z * a.fail y z + |diff a.P a.T y z| := by
    unfold fail bad
    split
    · simp [abs_nonneg]
    · linarith [neg_le_abs (diff a.P a.T y z)]
  rw [eq]
  have e1 := sum_le_sum (s := univ) (fun y _ => sum_le_sum (s := univ) (fun z _ => hh y z))
  simp only [sum_add_distrib] at e1
  have dd : distTV a.P a.T ≤ a.d := defect_const a.q a.pos a.even a.b a.b0 a.eq
  unfold distTV at dd
  unfold beta avg
  linarith

lemma gap_av : a.avg a.gap ≤ 2*(2*a.beta + 2*a.d + 9/1250) := by
  have hh := a.av_le _ _ a.gap_le
  have h1 : a.avg (fun _ _ => 9/1250) = 9/1250 := by
    simp only [avg,← sum_mul,a.jn,a.pn,one_mul]
  have h2 (f : G → G → ℝ) : a.avg (fun x y => 2 * f x y) = 2 * a.avg f := by
    unfold avg
    simp only [mul_sum, mul_left_comm _ (2:ℝ)]
  rw [h2,a.av_add,a.av_add,a.cross_diag,h1] at hh
  linarith [a.cross_end]

def low (x : G) : ℝ := if 100 ≤ (Fintype.card G : ℝ)*a.C x then 0 else 1
lemma low_av : a.avg (fun x _ => a.low x) ≤ 100 * a.B / ((Fintype.card G : ℝ) * a.Z) := by
  simp only [avg, ← sum_mul, a.jn]
  unfold B
  rw [mul_sum,sum_div]
  apply sum_le_sum
  intro x _
  have hc : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hz := a.zp
  have hq := a.pos x
  unfold low
  split
  · rw [mul_zero]
    positivity
  · rename_i h
    change a.q x * a.C x / a.Z * 1 ≤ _
    rw [mul_one]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) hq.le]

def gRow (x : G) := ∑ y, a.T x y * a.gap x y
def bRow (x : G) := ∑ y, a.T x y * a.fail x y

lemma find_row (hd : a.d ≤ 1/10^12) (ha : a.alpha ≤ 1/10^12)
    (hl : 100*a.B/((Fintype.card G : ℝ)*a.Z) ≤ 1/10000) :
    ∃ x, 100 ≤ (Fintype.card G : ℝ)*a.C x ∧ a.gRow x < 1/40 ∧ a.bRow x < 1/10 := by
  have bb := a.beta_bound hd ha
  have bound : a.avg a.gap + 2*a.beta + a.avg (fun x _ => a.low x) < 1/40 := by
    linarith [a.gap_av,a.low_av]
  have id : (∑ x, a.P x * (a.gRow x + 2*a.bRow x + a.low x)) =
      a.avg a.gap + 2*a.beta + a.avg (fun x _ => a.low x) := by
    have hh : a.avg (fun x _ => a.low x) = ∑ x, a.P x * a.low x := by
      simp only [avg, ← sum_mul, a.jn]
    rw [hh]
    simp only [avg,beta,J,gRow,bRow,mul_add,mul_sum,sum_add_distrib,mul_assoc]
    congr 2
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    ring
  rw [← id] at bound
  by_contra! h
  have ge (x : G) : 1/40 ≤ a.gRow x + 2*a.bRow x + a.low x := by
    have gb : 0 ≤ a.gRow x := sum_nonneg fun y _ =>
      mul_nonneg (a.tp x y) (sum_nonneg fun _ _ => abs_nonneg _)
    have bf : 0 ≤ a.bRow x := sum_nonneg fun y _ =>
      mul_nonneg (a.tp x y) (a.fail_range x y).1
    unfold low
    split
    · rename_i hg
      by_contra! hv
      linarith [h x hg (by linarith)]
    · linarith
  have lhs := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (ge x) (a.pp x)
  rw [← sum_mul, a.pn] at lhs
  linarith

theorem impossible (gen : ∀ t : G, t ≠ 0 → ∀ g : G, ∃ n : ℕ, n • t = g)
    (hd : a.d ≤ 1/10^12) (ha : a.alpha ≤ 1/10^12)
    (hl : 100*a.B/((Fintype.card G : ℝ)*a.Z) ≤ 1/10000)
    (hatom : a.q 0 ≤ 1/2) : False := by
  obtain ⟨x,hx,hg,hb⟩ := a.find_row hd ha hl
  have atom : a.T x x ≤ 1/2 := by
    apply (div_le_iff₀ (a.cp x)).mpr
    rw [sub_self]
    have ex : a.C x = a.q x + a.b := a.eq _
    linarith [mul_le_mul_of_nonneg_left hatom (a.pos x).le, a.b0]
  let S := univ.filter (fun y => nice a.b (a.C x) (a.C y) (a.C (x-y)))
  refine row_exclusion gen a.T a.reflect x (a.tp x) (a.tn x) atom hg S ?_ ?_
  · intro y hy
    have h := (mem_filter.mp hy).2
    have lower : 9963/10000*a.C x ≤ a.q y := by
      have ex : a.C y = a.q y + a.b := a.eq _
      linarith [h.1]
    have h1 := (a.nice_ratio x y h).1
    have hh : 1/2*a.C x ≤ a.T x y := by linarith [a.cp x]
    have hn : 0 ≤ (Fintype.card G : ℝ) := Nat.cast_nonneg _
    linarith [mul_le_mul_of_nonneg_left hh hn]
  · have total : (∑ y ∈ S, a.T x y) + a.bRow x = 1 := by
      unfold S bRow
      rw [sum_filter,← sum_add_distrib,← a.tn x]
      apply sum_congr rfl
      intro y _
      unfold fail bad
      split <;> ring
    linarith

end Law
end
end PhasePath

/-! ## 4. A finite idempotent bound -/

open Finset
namespace PhasePath
noncomputable section
variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- Finite idempotent bound. The size condition here is linear, since
    the central atom T_x(x) is at most q(0). -/
theorem finite_bound (gen : ∀ t : G, t ≠ 0 → ∀ g : G, ∃ n : ℕ, n • t = g)
    (f : G → ℝ) (B : ℝ) (hf : ∀ x, 0 < B + f x)
    (h0 : 0 < f 0) (hmax : ∀ x, f x ≤ f 0) (he : ∀ x, f (-x) = f x)
    (hs : ∑ x, f x = 0) (hid : ∀ x, cv f x = (Fintype.card G:ℝ)*f x)
    (hsize : 2*(B+f 0) ≤ (Fintype.card G : ℝ)) :
    f 0 + B^3 < 10^12*B^4 := by
  let m := (Fintype.card G:ℝ)
  have hm : 0 < m := by unfold m; exact_mod_cast Fintype.card_pos
  let q := fun x => (B+f x)/m
  let b := (B^2-B)/m
  have qp (x) : 0 < q x := div_pos (hf x) hm
  have qe (x) : q (-x) = q x := by unfold q; rw [he]
  have s : ∑ x, q x = B := by
    unfold q
    rw [← sum_div,sum_add_distrib,hs,add_zero,sum_const,nsmul_eq_mul,card_univ]
    change m*B/m=B
    field_simp
  have hcv (x : G) : cv q x = q x + b := by
    have sub : ∑ y, f (x-y) = 0 := by
      rw [← hs]
      exact Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)
    have term (y : G) : q y * q (x-y) =
        (B^2 + B*f (x-y) + B*f y + f y * f (x-y))/m^2 := by
      unfold q
      ring
    have cf : ∑ y, f y * f (x-y) = m*f x := hid _
    unfold cv
    simp_rw [term]
    rw [← sum_div, sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
        sub,hs,cf,sum_const,nsmul_eq_mul,card_univ]
    change (m*B^2+B*0+B*0+m*f x)/m^2=(B+f x)/m+(B^2-B)/m
    field_simp
    ring
  have one : 1 ≤ B := by
    have h : cv q 0 ≤ B*q 0 := by
      rw [← s, sum_mul]
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (qp i).le
      exact div_le_div_of_nonneg_right (by linarith [hmax (0-i)]) hm.le
    rw [hcv] at h
    unfold q b at h
    field_simp at h
    by_contra! hbad
    nlinarith [mul_pos h0 (sub_pos.mpr hbad)]
  have hb : 0 ≤ b := div_nonneg (by nlinarith) hm.le
  let a : Law G := ⟨q,b,qp,qe,hb,hcv⟩
  have az : a.Z = (f 0 + B^3)/m := by
    have id (x) : q x * cv q x = q x*q (0-x) + q x*b := by
      rw [hcv,zero_sub,qe,mul_add]
    change (∑ x, q x * cv q x) = _
    simp_rw [id]
    rw [sum_add_distrib,← sum_mul,s]
    change cv q 0 + B*b = _
    rw [hcv]
    unfold q b
    ring
  have ab : a.B = B := s
  have mb : m*a.Z = f 0+B^3 := by rw [az]; field_simp
  have hb1 : 0 < B := by linarith
  have hb4 : B ≤ B^4 := by nlinarith [show 1 ≤ B^3 by exact one_le_pow₀ one]
  by_contra! big
  have hz := a.zp
  have hu : 1000000000000*B^4 ≤ m*a.Z := by rw [mb]; linarith
  apply a.impossible gen
  · unfold Law.d
    rw [ab]
    change (B^2-B)/m*B^2/a.Z ≤ _
    field_simp
    nlinarith [show 0 ≤ B^3 by positivity]
  · unfold Law.alpha
    rw [ab]
    change (B^2-B)/m*B/a.Z ≤ _
    field_simp
    nlinarith [show B^3 ≤ B^4 by nlinarith [show 0 ≤ B^3 by positivity]]
  · rw [ab]
    change 100*B/(m*a.Z) ≤ _
    apply (div_le_iff₀ (mul_pos hm hz)).mpr
    linarith
  · exact (div_le_iff₀ hm).mpr (by change 2*(B+f 0) ≤ m at hsize; linarith)
end
end PhasePath

/-! ## 5. Sampling integral frequencies -/

open Finset ZMod AddChar
namespace PhasePath
noncomputable section
open Classical

def cosine (S : Finset ℕ) (t : ℝ) := ∑ a ∈ S, Real.cos (2*Real.pi*a*t)
variable {p : ℕ} [NeZero p]
def sample (S : Finset ℕ) (x : ZMod p) : ℝ := 2*cosine S (x.val / (p:ℝ))
def wave {ι : Type} [Fintype ι] (k : ι → ZMod p) (x : ZMod p) : ℂ :=
  ∑ i, stdAddChar (k i * x)

lemma orth (t : ZMod p) : ∑ i, stdAddChar (t*i) = if t = 0 then (p:ℂ) else 0 := by
  split_ifs with h
  · simp only [h,zero_mul,map_zero_eq_one,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar p h)

lemma wave_cv {ι : Type} [Fintype ι] (k : ι → ZMod p) (h : Function.Injective k)
    (x : ZMod p) : ∑ y, wave k y * wave k (x-y) = (p:ℂ)*wave k x := by
  have term (i j : ι) : ∑ y, stdAddChar (k i*y) * stdAddChar (k j*(x-y)) =
      if i = j then (p:ℂ)*stdAddChar (k i*x) else 0 := by
    have a (y : ZMod p) : k i*y + k j*(x-y) = (k i-k j)*y+k j*x := by ring
    simp only [← map_add_eq_mul, a]
    simp only [map_add_eq_mul, ← sum_mul, orth, sub_eq_zero, h.eq_iff]
    split <;> simp_all
  unfold wave
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [term, sum_ite_eq', mem_univ, if_true]

def freq (p : ℕ) (S : Finset ℕ) (i : S × Bool) : ZMod p :=
  if i.2 then (i.1.val : ZMod p) else -(i.1.val : ZMod p)

omit [NeZero p] in
lemma freq_info (S : Finset ℕ) (hs : ∀ i ∈ S, 0 < i) (hp : ∀ i ∈ S, 2*i < p) :
    Function.Injective (freq p S) ∧ (∀ i, freq p S i ≠ 0) := by
  have sm (i : S) : i.val < p := by have := hp i i.property; omega
  have same (i j : S) (h : (i.val : ZMod p) = (j.val : ZMod p)) : i=j := by
    have hv := congrArg ZMod.val h
    rw [val_natCast_of_lt (sm i),val_natCast_of_lt (sm j)] at hv
    exact Subtype.ext hv
  have nz (n : ℕ) (hn : 0 < n) (lt : n < p) : (n:ZMod p) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [val_natCast_of_lt lt, ZMod.val_zero] at hv
    omega
  have opp (i j : S) : (i.val:ZMod p) ≠ -(j.val:ZMod p) := by
    have h1 := hp i i.property
    have h2 := hp j j.property
    have h3 := hs i i.property
    intro h
    apply nz (i.val+j.val) (by omega) (by omega)
    rw [Nat.cast_add,h,neg_add_cancel]
  constructor
  · rintro ⟨i,b⟩ ⟨j,c⟩ h
    cases b <;> cases c <;> simp [freq] at h ⊢
    · exact same i j h
    · exact (opp j i h.symm).elim
    · exact (opp i j h).elim
    · exact same i j h
  · rintro ⟨i,b⟩
    cases b <;> simp [freq,nz _ (hs _ i.property) (sm i)]

lemma exp_pair (a : ℕ) (x : ZMod p) :
    stdAddChar ((a:ZMod p)*x) + stdAddChar (-(a:ZMod p)*x) =
    2*(Real.cos (2*Real.pi*a*(x.val/(p:ℝ))) : ℂ) := by
  have h : (a:ZMod p)*x = ((a*x.val:ℕ) : ZMod p) := by rw [Nat.cast_mul,natCast_zmod_val]
  rw [neg_mul,h, stdAddChar_apply,toCircle_natCast]
  rw [← Int.cast_natCast (R := ZMod p) (a*x.val),← Int.cast_neg,stdAddChar_coe,
      Complex.ofReal_cos]
  unfold Complex.cos
  push_cast
  ring_nf

lemma sample_wave (S : Finset ℕ) (x : ZMod p) :
    (sample S x : ℂ) = wave (freq p S) x := by
  unfold sample cosine wave
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,freq,if_true,Bool.false_eq_true,if_false,exp_pair,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_ofNat,mul_sum]
  exact sum_subtype S (fun _ => Iff.rfl) (fun i => 2*(Real.cos (2*Real.pi*i*(x.val/(p:ℝ))) : ℂ))

lemma sample_even (S : Finset ℕ) (x : ZMod p) : sample S (-x) = sample S x := by
  apply Complex.ofReal_injective
  rw [sample_wave, sample_wave]
  unfold wave
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp [freq,mul_neg,neg_mul,add_comm]

omit [NeZero p] in
lemma sample_zero (S : Finset ℕ) : sample S (0 : ZMod p) = 2*S.card := by
  simp [sample,cosine]
omit [NeZero p] in
lemma sample_max (S : Finset ℕ) (x : ZMod p) : sample S x ≤ sample S (0 : ZMod p) := by
  rw [sample_zero]
  unfold sample cosine
  have hh := sum_le_sum (s := S) (fun i _ => Real.cos_le_one (2*Real.pi*(i:ℝ)*(x.val/(p:ℝ))))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  linarith
lemma sample_mean (S : Finset ℕ) (hs : ∀ i ∈ S, 0 < i) (hp : ∀ i ∈ S, 2*i < p) :
    ∑ x : ZMod p, sample S x = 0 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,sample_wave,wave,Complex.ofReal_zero]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [orth,if_neg ((freq_info S hs hp).2 i)]
lemma sample_id (S : Finset ℕ) (hs : ∀ i ∈ S, 0 < i) (hp : ∀ i ∈ S, 2*i < p)
    (x : ZMod p) : ∑ y, sample S y * sample S (x-y) =
    (Fintype.card (ZMod p):ℝ) * sample S x := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, sample_wave, ZMod.card]
  exact wave_cv _ (freq_info S hs hp).1 x

end
end PhasePath

/-! ## 6. The cosine theorem -/

/- Log-free quarter-power lower bound for the negative minimum of a cosine sum.
   No assumptions about the frequency span, beyond positivity and finiteness. -/
open Finset
namespace PhasePath
noncomputable section

/-- Raise a weak lower floor to a strict one while keeping the required
    strict numerical inequality. -/
lemma slack {n K : ℝ} (hn : 0 < n) (hk : 0 ≤ K) (big : 10^12*K^4 ≤ n) :
    ∃ B : ℝ, K < B ∧ 10^12*B^4 < n+B^3 := by
  have h : 10^12*K^4 < n+K^3 := by
    rcases hk.eq_or_lt with ht|ht
    · rw [← ht]; norm_num; linarith
    · linarith [show 0 < K^3 by positivity]
  have op : IsOpen {x : ℝ | 10^12*x^4 < n+x^3} :=
    isOpen_lt (continuous_const.mul (continuous_id.pow 4))
              (continuous_const.add (continuous_id.pow 3))
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp op K h
  refine ⟨K+δ/2,by linarith,hd ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (by positivity)]
  linarith

/-- Form with any nonnegative lower-floor parameter K. -/
theorem chowla_floor (S : Finset ℕ) (hs : ∀ a ∈ S, 0 < a) (hne : S.Nonempty)
    (K : ℝ) (hk : 0 ≤ K) (floor : ∀ t : ℝ, -K ≤ cosine S t) :
    (S.card : ℝ) < 8 * 10^12 * K^4 := by
  have hn : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hne
  by_contra! h
  obtain ⟨B,hB,hgap⟩ := slack (n := 2*(S.card:ℝ)) (K := 2*K)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨m,hm⟩ := exists_nat_gt (2*(B + 2*(S.card:ℝ)))
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (m+2*S.sup id+1)
  let _ : Fact p.Prime := ⟨hprime⟩
  have sep (i : ℕ) (hi : i ∈ S) : 2*i < p := by
    have hh : i ≤ S.sup id := le_sup (f := id) hi
    omega
  let f : ZMod p → ℝ := sample S
  have hv : f 0 = 2*(S.card:ℝ) := sample_zero S
  have hf (x : ZMod p) : 0 < B + f x := by
    change 0 < B + 2*cosine S (x.val/(p:ℝ))
    linarith [floor (x.val/(p:ℝ))]
  have sz : 2*(B+f 0) ≤ (Fintype.card (ZMod p) : ℝ) := by
    rw [hv,ZMod.card]
    exact hm.le.trans (by exact_mod_cast (show m ≤ p by omega))
  have ub := finite_bound (prime_gen p) f B hf (by linarith) (sample_max S) (sample_even S)
    (sample_mean S hs sep) (sample_id S hs sep) sz
  linarith

/-- Explicit witness formulation. sqrt(sqrt u) is u to the power 1/4. -/
theorem chowla_quarter (S : Finset ℕ) (hs : ∀ a ∈ S, 0 < a) (hne : S.Nonempty) :
    ∃ t : ℝ, (∑ a ∈ S, Real.cos (2*Real.pi*a*t)) <
        -Real.sqrt (Real.sqrt ((S.card:ℝ) / (8 * 10^12))) := by
  let r := (S.card : ℝ) / (8 * 10^12)
  have h0 : 0 ≤ r := by unfold r; positivity
  have hr : (Real.sqrt (Real.sqrt r))^4 = r := by
    rw [show (4:ℕ) = 2*2 by norm_num, pow_mul,
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt h0]
  by_contra! h
  have w := chowla_floor S hs hne (Real.sqrt (Real.sqrt r)) (Real.sqrt_nonneg _) h
  rw [hr] at w
  unfold r at w
  linarith

/-- Equivalent angle convention without a 2π factor in the sum. -/
theorem chowla_radians (S : Finset ℕ) (hs : ∀ a ∈ S, 0 < a) (hne : S.Nonempty) :
    ∃ θ : ℝ, (∑ a ∈ S, Real.cos (a*θ)) <
        -Real.sqrt (Real.sqrt ((S.card:ℝ) / (8 * 10^12))) := by
  obtain ⟨t,ht⟩ := chowla_quarter S hs hne
  refine ⟨2*Real.pi*t, ?_⟩
  have eq (a : ℕ) : (a:ℝ)*(2*Real.pi*t) = 2*Real.pi*a*t := by ring
  simp_rw [eq]
  exact ht

end
end PhasePath

#print axioms PhasePath.chowla_floor
#print axioms PhasePath.chowla_quarter
#print axioms PhasePath.chowla_radians
#check PhasePath.chowla_quarter
#check PhasePath.chowla_radians
