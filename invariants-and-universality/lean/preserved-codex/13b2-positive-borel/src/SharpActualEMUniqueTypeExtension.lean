import SharpRelativization
set_option autoImplicit false
set_option warningAsError true
open IU16410
namespace IU13B2.Dyadic.InternalTree.Loom

variable {X : Type}

def emAnd (p q : Formula) : Formula := .imp (.imp p (.imp q .bot)) .bot
def emEx (p : Formula) : Formula := .imp (.all (.imp p .bot)) .bot

private theorem emAnd_sat (r : X → X → Prop) (C : X → Prop) (s : Nat → X) (p q : Formula) :
    sharpClassSat r C s (emAnd p q) ↔ sharpClassSat r C s p ∧ sharpClassSat r C s q := by
  classical
  simp only [emAnd,sharpClassSat,imp_false,not_imp,Classical.not_not]

private theorem emEx_sat (r : X → X → Prop) (C : X → Prop) (s : Nat → X) (p : Formula) :
    sharpClassSat r C s (emEx p) ↔ ∃ x, C x ∧ sharpClassSat r C (push x s) p := by
  classical
  change (¬ ∀ x, C x → ¬ sharpClassSat r C (push x s) p) ↔ _
  exact ⟨fun h => Classical.byContradiction fun k => h fun x hx e => k ⟨x,hx,e⟩,
    fun ⟨x,hx,e⟩ h => h x hx e⟩

theorem sharp_actual_em_rename_sat (r : X → X → Prop) (C : X → Prop)
    (f : Formula) (ρ : Nat → Nat) (s : Nat → X) :
    sharpClassSat r C s (sharpRename ρ f) ↔ sharpClassSat r C (s ∘ ρ) f := by
  induction f generalizing ρ s with
  | eq _ _ | mem _ _ | bot => rfl
  | imp p q ep eq => exact imp_congr (ep _ _) (eq _ _)
  | all p ih =>
    have e (x : X) : push x s ∘ push 0 (fun i => ρ i+1) = push x (s ∘ ρ) := by
      funext i
      cases i <;> rfl
    exact forall_congr' (fun x => imp_congr Iff.rfl ((ih _ _).trans (by rw [e x])))


/-- Eliminate the new output slot by existentially binding its selector and
the probe together. Both formulas see the identical extended environment. -/
theorem sharp_actual_em_selector_probe (r : X → X → Prop) (C : X → Prop)
    (s : Nat → X) (q : Formula) (x : X) (xc : C x)
    (sx : sharpClassSat r C (push x s) q)
    (ux : ∀ z, C z → sharpClassSat r C (push z s) q → z = x) (f : Formula) :
    sharpClassSat r C s (emEx (emAnd q f)) ↔
      sharpClassSat r C (push x s) f := by
  rw [emEx_sat]
  constructor
  · rintro ⟨z,zc,h⟩
    obtain ⟨qz,fz⟩ := (emAnd_sat _ _ _ _ _).mp h
    exact ux z zc qz ▸ fz
  · intro fx
    exact ⟨x,xc,(emAnd_sat _ _ _ _ _).mpr ⟨sx,fx⟩⟩

/-- Complete ordinary types extend along the same uniquely defining formula. -/
theorem sharp_actual_em_unique_type_extend (r : X → X → Prop) (C T : X → Prop)
    (s t : Nat → X) (q : Formula) (x y : X)
    (base : ∀ f : Formula, sharpClassSat r C s f ↔ sharpClassSat r T t f)
    (xc : C x) (yt : T y)
    (sx : sharpClassSat r C (push x s) q)
    (sy : sharpClassSat r T (push y t) q)
    (ux : ∀ z, C z → sharpClassSat r C (push z s) q → z = x)
    (uy : ∀ z, T z → sharpClassSat r T (push z t) q → z = y) :
    ∀ f : Formula, sharpClassSat r C (push x s) f ↔ sharpClassSat r T (push y t) f := by
  intro f
  exact (sharp_actual_em_selector_probe r C s q x xc sx ux f).symm.trans
    ((base (emEx (emAnd q f))).trans
      (sharp_actual_em_selector_probe r T t q y yt sy uy f))

/-- In the uniqueness test the competitor is slot zero, the selected
value is slot one and the original parameters start at slot two. -/
def sharpEMUniqueSelector (q : Formula) : Formula :=
  emAnd q (.all (.imp (sharpRename (push 0 (fun i => i + 2)) q) (.eq 0 1)))

theorem sharp_actual_em_unique_selector_sat (r : X → X → Prop) (C : X → Prop)
    (s : Nat → X) (q : Formula) (x : X) :
    sharpClassSat r C (push x s) (sharpEMUniqueSelector q) ↔
      sharpClassSat r C (push x s) q ∧
        ∀ z, C z → sharpClassSat r C (push z s) q → z = x := by
  unfold sharpEMUniqueSelector
  rw [emAnd_sat]
  refine and_congr Iff.rfl ?_
  change (∀ z, C z → sharpClassSat r C (push z (push x s))
    (sharpRename (push 0 (fun i => i + 2)) q) → z = x) ↔ _
  refine forall_congr' fun z => imp_congr Iff.rfl (imp_congr ?_ Iff.rfl)
  have slots : push z (push x s) ∘ push 0 (fun i => i + 2) = push z s := by
    funext i
    cases i <;> rfl
  rw [sharp_actual_em_rename_sat,slots]

/-- One source witness and its uniqueness proof suffice. The transported
value is chosen before the probe and therefore works for every probe. -/
theorem sharp_actual_em_unique_type_transport (r : X → X → Prop) (C T : X → Prop)
    (s t : Nat → X) (q : Formula) (x : X)
    (base : ∀ f : Formula, sharpClassSat r C s f ↔ sharpClassSat r T t f)
    (xc : C x) (sx : sharpClassSat r C (push x s) q)
    (ux : ∀ z, C z → sharpClassSat r C (push z s) q → z = x) :
    ∃ y, T y ∧ sharpClassSat r T (push y t) q ∧
      (∀ z, T z → sharpClassSat r T (push z t) q → z = y) ∧
      ∀ f : Formula, sharpClassSat r C (push x s) f ↔ sharpClassSat r T (push y t) f := by
  have h : sharpClassSat r C s (emEx (sharpEMUniqueSelector q)) :=
    (emEx_sat _ _ _ _).mpr
      ⟨x,xc,(sharp_actual_em_unique_selector_sat r C s q x).mpr ⟨sx,ux⟩⟩
  obtain ⟨y,yt,hy⟩ := (emEx_sat r T t (sharpEMUniqueSelector q)).mp
    ((base (emEx (sharpEMUniqueSelector q))).mp h)
  obtain ⟨sy,uy⟩ := (sharp_actual_em_unique_selector_sat r T t q y).mp hy
  exact ⟨y,yt,sy,uy,sharp_actual_em_unique_type_extend r C T s t q x y base xc yt sx sy ux uy⟩

end IU13B2.Dyadic.InternalTree.Loom
