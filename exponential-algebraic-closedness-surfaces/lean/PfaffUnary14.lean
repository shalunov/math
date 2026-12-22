module
public import GlobalPfaff14
@[expose] public section
noncomputable section
open FirstOrder FirstOrder.Language Set Function
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
variable {α : Type}

def trig (s : Bool) (t : ℝ) := if s then compactSin t else compactCos t
def ends (s : Bool) (x : ℝ) : ℝ := if x=(-1) ∨ x=1 then (if s then 0 else -1) else 0

theorem trig_middle (s : Bool) {t q : ℝ} (ht : |t|<1) (hq : Real.arctan q=Real.pi*t/2) :
    trig s t = ratio s q := by
  have E := doubleTrig s q
  rw [hq,show 2*(Real.pi*t/2)=Real.pi*t by ring] at E
  cases s <;> simpa [trig,compactSin,compactCos,ht.le] using E

theorem trig_outer (s : Bool) {t : ℝ} (ht : ¬ |t|<1) : trig s t=ends s t := by
  by_cases e : t=(-1) ∨ t=1
  · rcases e with rfl|rfl <;> cases s <;> simp [trig,ends,compactSin,compactCos]
  have hab : ¬ |t|≤1 := by
    intro h
    have ha := abs_le.mp h
    apply ht
    apply abs_lt.mpr;constructor <;> by_contra hn <;> apply e <;> first | left;linarith [ha.1] | right;linarith [ha.2]
  cases s <;> simp [trig,ends,compactSin,compactCos,e,hab]

theorem dt (s : Bool) {f : (α→ℝ)→ℝ} (hf : D f) : D (fun w => trig s (f w)) := by
  let t := fun w : Option α→ℝ => f (w∘some)
  have ht : D t := reroute_coordinate hf some
  let mid := fun w => |t w|<1
  have hm : P mid := by
    simpa [P,DPIn,mid,abs_lt,Set.inter_def] using (lt (c (-1)) ht).inter (lt ht (c 1))
  have he : P (fun w => t w=(-1) ∨ t w=1) := (ht.ofPred_eq (c (-1))).union (ht.ofPred_eq (c 1))
  have het : D (fun w => ends s (t w)) := DefinableFun.ite he (c (if s then 0 else -1)) (c 0)
  let A := Option α⊕Unit
  let τ := fun w : A→ℝ => t (w∘Sum.inl)
  let Q := fun (q u y : ℝ) => Real.arctan q=Real.pi*u/2 ∧ ratio s q=y
  have hτ : D τ := reroute_coordinate ht Sum.inl
  have hQ : P (fun w : A→ℝ => Q (w (.inr ())) (τ w) (w (.inl none))) :=
    ((atn (v _)).ofPred_eq (div (mul (c Real.pi) hτ) (c 2))).inter ((d_ratio s (v _)).ofPred_eq (v _))
  have h' : P (fun w : Option α→ℝ => (mid w ∧ ∃z:Unit→ℝ,Q (z ()) (t w) (w none)) ∨
      (¬mid w ∧ ends s (t w)=w none)) :=
    (hm.inter (hQ.exists_of_finite (α := Option α) (β := Unit))).union (hm.compl.inter (het.ofPred_eq (v none)))
  unfold D DFIn DefinableFun
  unfold P DPIn at h'
  convert h' using 1
  ext w
  change trig s (t w)=w none ↔ (mid w ∧ ∃z:Unit→ℝ,Q (z ()) (t w) (w none)) ∨ (¬mid w ∧ ends s (t w)=w none)
  by_cases h : mid w
  · simp only [h,true_and,not_true_eq_false,false_and,or_false]
    constructor
    · intro e;obtain ⟨q,hq⟩ := half_angle h
      exact ⟨fun _ => q,hq,(trig_middle s h hq).symm.trans e⟩
    rintro ⟨z,hq,eq⟩;exact (trig_middle s h hq).trans eq
  simp [h,trig_outer s h]

theorem to_new : FInterpret lang base ℝ := by
  intro n s;cases s with
  | plus => exact add (v 0) (v 1)
  | minus => exact sub (v 0) (v 1)
  | times => exact mul (v 0) (v 1)
  | inv => exact sym .inv _ (fun j => v j)
  | ltFlag => exact sym .ltFlag _ (fun j => v j)
  | exp => exact sym .exp _ (fun j => v j)
  | sinR => exact dt true (v 0)
  | cosR => exact dt false (v 0)

/-- All finite-parameter first-order definable sets in the EAC real reduct
are exactly those of the real ordered field with global exp and arctan. -/
theorem same_sets {S : Set (α→ℝ)} :
    (univ : Set ℝ).Definable lang S ↔ (univ : Set ℝ).Definable base S :=
  ⟨translate_set to_new (fun _ e => e.elim),translate_set from_old (fun _ e => e.elim)⟩

theorem unary_iff_exp_arctan : Unary ↔ ∀ {m : ℕ} (P : Space m→ℝ→Prop),
    DPIn base (fun v : Option (Fin m)→ℝ => P (v∘some) (v none)) →
    ∃K,∀x,interior {t | P x t}=∅ → Size (P x) K := by
  rw [unary_iff_real]
  exact ⟨fun H _ P h => H P (same_sets.mpr h),fun H _ P h => H P (same_sets.mp h)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The only two nonalgebraic primitive functions belong to one explicit,
globally nonsingular, triangular polynomial differential chain. -/
theorem chain (x : ℝ) :
    let g := fun t : ℝ => (1+t^2)⁻¹
    HasDerivAt g (-2*x*(g x)^2) x ∧ HasDerivAt Real.arctan (g x) x ∧
      HasDerivAt Real.exp (Real.exp x) x := by
  dsimp only
  refine ⟨?_,Real.hasDerivAt_arctan' x,Real.hasDerivAt_exp x⟩
  have h := (((hasDerivAt_id x).pow 2).const_add 1).inv (by dsimp; positivity)
  convert! h using 1 <;> simp [id_eq,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
