import IUClassWeight
/-!
Finite Borel dimension yields bounded-radius witnesses uniformly on
all pairs at any requested distance R, including nonadjacent pairs.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}
open Weiss MeasureTheory
open scoped ENat
variable [MeasurableSpace X]
variable [StandardBorelSpace X]

namespace Taper
variable {r b D R : ℕ} {E : X → X → Prop} {x y z : X} {ε : ℝ}

def total (B : BG G) (E : X → X → Prop) (r b : ℕ) (x : X) :=
  ∑ z ∈ bag B E r b x, w G E r x z

theorem total_m (B : BG G) (m : BorelRel E) (p : Partition G D r b E) :
    Measurable (total B E r b) := by
  have wm := w_m B m p
  refine B.sum measurable_id _ _ ?_ ?_ wm
  · exact fun _ _ hz => near_reach (B.ball_iff.mp (mem_filter.mp hz).1)
  · have e : Borel (fun u : X × X => w G E r u.1 u.2 = 0) :=
      measurableSet_eq_fun wm measurable_const
    exact e.not.congr fun _ => (bag_iff B p).symm

theorem lower (B : BG G) (m : BorelRel E) (p : Partition G D r b E)
    (hr : 0 < r) (x : X) : (r : ℝ) ≤ total B E r b x := by
  obtain ⟨y,e,hy⟩ := Set.exists_min_image {y | E x y} (embeddingReal X)
    ((p.finite B m).finite _) ⟨x,p.eqv.refl _⟩
  have yl : lowest E y := fun z h => hy z (p.eqv.trans e h)
  have n : distTo G E r x y = 0 := Nat.eq_zero_of_le_zero
    (Nat.find_min' (cap_choice G E r x y) (.inr ⟨x,near_self _ _ _,e⟩))
  have t : w G E r x y = (r : ℝ) := by simp [w,yl,n]
  have c : (0 : ℝ) < r := by exact_mod_cast hr
  have mem := (bag_iff B p).mpr (t.symm ▸ c.ne' : w G E r x y ≠ 0)
  exact t.symm.trans_le (single_le_sum (f:=w G E r x) (fun z _ => w_pos _ _ _ _ z) mem)

def row (B : BG G) (E : X → X → Prop) (r b : ℕ) (x z : X) :=
  w G E r x z / total B E r b x

theorem off (B : BG G) (p : Partition G D r b E) {x z : X} (h : ¬ Near G (r+b) x z) :
    row B E r b x z = 0 := by
  have e : w G E r x z = 0 := by_contradiction fun t =>
    h (B.ball_iff.mp (mem_filter.mp ((bag_iff B p).mpr t)).1)
  simp [row,e]

theorem normalized (B : BG G) (m : BorelRel E) (p : Partition G D r b E)
    (hr : 0 < r) (he : 0 < ε)
    (δ : (4 : ℝ) * (D+1) * R ≤ ε * r) :
    Law G R ε (row B E r b) := by
  have tr (x : X) : 0 < total B E r b x :=
    (show (0:ℝ) < r by exact_mod_cast hr).trans_le (lower B m p hr x)
  have z (x : X) (y : X) (h : y ∉ bag B E r b x) : w G E r x y = 0 :=
    by_contradiction fun t => h ((bag_iff B p).mpr t)
  refine ⟨(w_m B m p).div ((total_m B m p).comp measurable_fst),
    fun x t => div_nonneg (w_pos _ _ _ _ _) (tr x).le,
    fun _ _ a => off B p (fun t => a (near_reach t)),?_,?_⟩
  · intro x
    have a := hasSum_sum_of_ne_finset_zero (s:=bag B E r b x) (f:=row B E r b x)
      (fun y h => by simp [row,z x y h]) (L:=SummationFilter.unconditional X)
    convert a using 1
    simp_rw [row,div_eq_mul_inv]
    rw [← sum_mul]
    exact (mul_inv_cancel₀ (tr x).ne').symm
  intro x y h
  let S := bag B E r b x ∪ bag B E r b y
  have c : (S.card : ℝ) ≤ (D+1:ℝ) + (D+1:ℝ) := by
    exact_mod_cast ((card_union_le _ _).trans (Nat.add_le_add (size B p x) (size B p y)))
  have sum (v) (s : bag B E r b v ⊆ S) : ∑ t ∈ S, w G E r v t = total B E r b v :=
    (sum_subset s (fun t _ hn => z v t hn)).symm
  have est := normalize_bound (tr x) (tr y)
    (fun t hn => z x t (fun e => hn (mem_union_left _ e)))
    (fun t hn => z y t (fun e => hn (mem_union_right _ e))) (w_pos G E r y)
    (sum x subset_union_left) (sum y subset_union_right) (w_lip E r h)
  apply le_of_mul_le_mul_right _ (tr x)
  apply est.trans
  apply le_trans _ (δ.trans (mul_le_mul_of_nonneg_left (lower B m p hr x) he.le))
  have v := mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) R)
  linarith

end Taper

theorem bounded_rows (B : BG G) (a : asdimB G < ⊤) : UniformRows G := by
  obtain ⟨D,H⟩ := dimension_finite a
  intro R ε he
  obtain ⟨n,hn⟩ := exists_nat_gt ((4 : ℝ) * (D+1) * R / ε)
  let r := n+1
  have hr : 0 < r := Nat.succ_pos _
  have δ : (4 : ℝ) * (D+1) * R ≤ ε * r := by
    have t := (div_lt_iff₀ he).mp hn
    rw [mul_comm ε]
    exact t.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ n)) he.le)
  obtain ⟨b,E,m,p⟩ := H r hr
  exact ⟨_,r+b,Taper.normalized B m p hr he δ,fun _ _ h => Taper.off B p h⟩

end IUMedian
