import IUFaceDomain1794
import Assembly1795

/-! Pointwise evaluation of the actual W-name language over Set Ω.
No map from a forcing algebra to this algebra is postulated. -/
noncomputable section
namespace IU1795.Full
open Cardinal EastonBV EastonBV.Name EastonBV.SetFormula IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Full
universe u
variable {Ω X Y Z I : Type u} {κ θ q : Cardinal.{u}} {w : Ω}

abbrev Obj (Ω : Type u) := Name (Set Ω)
def Holds (w : Ω) (a b : Obj Ω) := w ∈ mem a b
def EqAt (w : Ω) (a b : Obj Ω) := w ∈ beq a b
def Edge (w : Ω) (f a b : Obj Ω) := Holds w (pair a b) f

theorem supAt {α : Sort*} (w : Ω) (f : α → Set Ω) :
    w ∈ (⨆ i, f i) ↔ ∃ i, w ∈ f i := Set.mem_iUnion

theorem infAt {α : Sort*} (w : Ω) (f : α → Set Ω) :
    w ∈ (⨅ i, f i) ↔ ∀ i, w ∈ f i := Set.mem_iInter

theorem meetAt (w : Ω) (p q : Set Ω) : w ∈ p ⊓ q ↔ w ∈ p ∧ w ∈ q := Iff.rfl

variable {a b c d f g : Obj Ω}
theorem EqAt.refl (a : Obj Ω) : EqAt w a a := by
  unfold EqAt
  rw [beq_refl]
  trivial

theorem EqAt.symm (h : EqAt w a b) : EqAt w b a := by
  unfold EqAt at *
  rwa [beq_symm]

theorem EqAt.trans (h : EqAt w a b) (k : EqAt w b c) : EqAt w a c :=
  beq_trans a b c ⟨h,k⟩

theorem Holds.move (h : Holds w a b) (i : EqAt w a c) (j : EqAt w b d) : Holds w c d :=
  mem_congr_set ((beq_iff b d).le.trans inf_le_left) ⟨j,mem_congr_item a c b ⟨i,h⟩⟩

theorem Edge.move (h : Edge w f a b) (i : EqAt w a c) (j : EqAt w b d) (k : EqAt w f g) :
    Edge w g c d :=
  Holds.move h ((show beq a c ⊓ beq b d ≤ beq (pair a b) (pair c d) from pair_congr inf_le_left inf_le_right) ⟨i,j⟩) k

theorem EqAt.pair (h : EqAt w (pair a b) (pair c d)) : EqAt w a c ∧ EqAt w b d := by
  unfold EqAt at *
  rwa [canonicalPair_beq_eq] at h

theorem subsetAt (a b : Obj Ω) : w ∈ sub a b ↔ ∀ z, Holds w z a → Holds w z b := by
  simp only [subset_formula,infAt,Set.mem_himp_iff,Holds]

theorem equalAt (a b : Obj Ω) : EqAt w a b ↔ ∀ z, Holds w z a ↔ Holds w z b := by
  unfold EqAt
  rw [beq_iff,meetAt,subsetAt,subsetAt]
  exact ⟨fun h z => ⟨h.1 z,h.2 z⟩,fun h => ⟨fun z => (h z).mp,fun z => (h z).mpr⟩⟩

theorem someAt (a : Obj Ω) (f : Obj Ω → Set Ω) :
    w ∈ allNameSome a f ↔ ∃ x, Holds w x a ∧ w ∈ f x := by
  simp only [allNameSome,supAt,meetAt,Holds]

theorem allAt (a : Obj Ω) (f : Obj Ω → Set Ω) :
    w ∈ allNameAll a f ↔ ∀ x, Holds w x a → w ∈ f x := by
  simp only [allNameAll,infAt,Set.mem_himp_iff,Holds]

structure Code (w : Ω) (A : Obj Ω) (X : Type u) where
  put : X → Obj Ω
  typed : ∀ x, Holds w (put x) A
  inj : ∀ {x y}, EqAt w (put x) (put y) → x = y
  cover : ∀ z, Holds w z A → ∃ x, EqAt w z (put x)

variable {A C : Obj Ω}
def Code.atSet (r : Code w A X) (e : EqAt w C A) : Code w C X where
  put := r.put
  typed x := (r.typed x).move (.refl _) e.symm
  inj := r.inj
  cover z h := r.cover z (h.move (.refl _) e)

def codes (w : Ω) (X : Type u) : Code w (keys (Set Ω) X) X where
  put := keyName (Set Ω)
  typed x := by
    unfold Holds keys
    rw [checkedCarrier_mem,supAt]
    exact ⟨x,EqAt.refl _⟩
  inj := by
    intro x y e
    unfold EqAt keyName at e
    rw [check_beq] at e
    split at e
    · exact Raw.label_inj _ _ (by assumption)
    · contradiction
  cover z h := by
    unfold Holds keys at h
    rw [checkedCarrier_mem,supAt] at h
    exact h

def ordinals (w : Ω) (o : Ordinal.{u}) : Code w (check (ordPreset o)) o.ToType where
  put i := check (ordLabel o i)
  typed i := by
    unfold Holds
    rw [checkedRoster_mem,supAt]
    exact ⟨i,EqAt.refl _⟩
  inj := by
    intro i j e
    unfold EqAt at e
    rw [check_beq] at e
    split at e
    · exact ordLabel_inj _ _ _ (by assumption)
    · contradiction
  cover z h := by
    unfold Holds at h
    rw [checkedRoster_mem,supAt] at h
    exact h

abbrev colors (w : Ω) (κ : Cardinal.{u}) : Code w (ord (Set Ω) κ) (Color κ) :=
  ordinals w κ.ord

end IU1795.Full
