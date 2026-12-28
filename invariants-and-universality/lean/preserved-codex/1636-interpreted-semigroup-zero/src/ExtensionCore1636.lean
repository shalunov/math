import IU1636Integral

/-! Membership and first-order truth on the quotient of *all* Easton
W-names. An ultrafilter selects truth values, not ground points. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A) {p q : A}

theorem both : U.holds (p ⊓ q) ↔ U.holds p ∧ U.holds q :=
  ⟨fun h => ⟨U.up inf_le_left h,U.up inf_le_right h⟩,fun h => U.meet h.1 h.2⟩

theorem either : U.holds (p ⊔ q) ↔ U.holds p ∨ U.holds q := by
  refine ⟨fun h => ?_,fun h => h.elim (U.up le_sup_left) (U.up le_sup_right)⟩
  by_contra hn
  push Not at hn
  have hn' : U.holds (p ⊔ q)ᶜ := by rw [compl_sup];exact U.meet ((U.neg _).mpr hn.1) ((U.neg _).mpr hn.2)
  exact (U.neg _).mp hn' h

theorem implies : U.holds (p ⇨ q) ↔ (U.holds p → U.holds q) := by
  rw [himp_eq,either,U.neg];tauto

def Stable (f : Name A → A) := ∀ x y, beq x y ⊓ f x ≤ f y

theorem witness {f : Name A → A} (hf : Stable f) :
    U.holds (⨆ x, f x) ↔ ∃ x, U.holds (f x) := by
  obtain ⟨x,hx⟩ := Raw.maximum f hf
  exact ⟨fun h => ⟨x,hx.symm ▸ h⟩,fun ⟨y,h⟩ => U.up (le_iSup f y) h⟩

theorem all_names {f : Name A → A} (hf : Stable f) :
    U.holds (⨅ x, f x) ↔ ∀ x, U.holds (f x) := by
  refine ⟨fun h x => U.up (iInf_le f x) h,fun h => ?_⟩
  by_contra hn
  have e := (U.neg _).mpr hn
  rw [compl_iInf] at e
  obtain ⟨x,hx⟩ := (witness U (f := fun x => (f x)ᶜ) (predicate_compl hf)).mp e
  exact (U.neg _).mp hx (h x)

def similar : Setoid (Name A) where
  r x y := U.holds (beq x y)
  iseqv := ⟨fun x => (beq_refl x).symm ▸ U.top,
    fun {x y} h => (beq_symm x y) ▸ h,
    fun {x y z} h g => U.up (beq_trans x y z) (U.meet h g)⟩

def Obj := Quotient (similar U)

def obj (x : Name A) : Obj U := Quotient.mk (similar U) x

theorem onto (a : Obj U) : ∃ x, obj U x = a := Quotient.exists_rep a
theorem eq_obj {x y : Name A} : obj U x = obj U y ↔ U.holds (beq x y) :=
  ⟨fun h => Quotient.exact h,fun h => @Quotient.sound _ (similar U) x y h⟩

theorem move_mem {x y z t : Name A} (e : U.holds (beq x y)) (f : U.holds (beq z t))
    (h : U.holds (mem x z)) : U.holds (mem y t) := by
  have hs : beq z t ≤ sub z t := by rw [beq_iff];exact inf_le_left
  exact U.up (mem_congr_set hs) (U.meet f (U.up (mem_congr_item x y z) (U.meet e h)))

instance : Membership (Obj U) (Obj U) :=
  ⟨Quotient.lift₂ (fun y x : Name A => U.holds (mem x y))
    (by
      intro y x t z hy hx
      exact propext ⟨move_mem U hx hy,
        move_mem U ((similar U).symm hx) ((similar U).symm hy)⟩)⟩

theorem mem_obj {x y : Name A} : obj U x ∈ obj U y ↔ U.holds (mem x y) := Iff.rfl

def sat : {n : ℕ} → SetFormula n → (Fin n → Obj U) → Prop
  | _,.equal i j,x => x i = x j
  | _,.member i j,x => x i ∈ x j
  | _,.bottom,_ => False
  | _,.impl f g,x => sat f x → sat g x
  | _,.all f,x => ∀ y, sat f (Fin.cons y x)

theorem stable_eval {n : ℕ} (f : SetFormula (n+1)) (x : Fin n → Name A) :
    Stable (fun y => f.eval (Fin.cons y x)) := by
  intro y z
  refine (f.eval_context _ _ (Fin.cons z x) ?_).le.trans inf_le_right
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero,Fin.cons_zero]
  · rw [Fin.cons_succ,Fin.cons_succ,beq_refl];exact le_top

theorem truth {n : ℕ} (f : SetFormula n) (x : Fin n → Name A) :
    sat U f (obj U ∘ x) ↔ U.holds (f.eval x) := by
  induction f with
  | equal i j => exact eq_obj U
  | member i j => exact mem_obj U
  | bottom => exact ⟨False.elim, U.bot⟩
  | impl f g hf hg => rw [sat,SetFormula.eval,implies,hf,hg]
  | all f ih =>
    rw [sat,SetFormula.eval,all_names U (stable_eval f x)]
    have e (y : Name A) : Fin.cons (obj U y) (obj U ∘ x) = obj U ∘ Fin.cons y x := by
      funext i;refine Fin.cases ?_ (fun j => ?_) i <;> simp
    constructor
    · intro h y
      exact (ih _).mp (e y ▸ h (obj U y))
    · intro h a
      obtain ⟨y,rfl⟩ := onto U a
      rw [e]
      exact (ih _).mpr (h y)

end IU.Model1636.Extension
