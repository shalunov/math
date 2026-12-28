import ExtensionFace1636

/-! Separation and replacement for every formula in the original
membership language, with an arbitrary finite list of parameters. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)

theorem obj_vec {n : ℕ} (x : Fin n → Name A) (y : Name A) :
    Fin.cons (obj U y) (obj U ∘ x) = obj U ∘ Fin.cons y x := by
  funext i;refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem parameters {n : ℕ} (v : Fin n → Obj U) : ∃ x, obj U ∘ x = v :=
  ⟨fun i => (onto U (v i)).choose,funext fun _ => (onto U _).choose_spec⟩

theorem separation {n : ℕ} (f : SetFormula (n+1)) (v : Fin n → Obj U) (a : Obj U) :
    ∃ b : Obj U, ∀ x, x ∈ b ↔ x ∈ a ∧ sat U f (Fin.cons x v) := by
  obtain ⟨w,rfl⟩ := parameters U v
  exact separate U (stable_eval f w) a (Q := fun x => sat U f (Fin.cons x (obj U ∘ w)))
    fun y => by rw [obj_vec,truth]

theorem collection_set {F : Name A → Name A → A}
    (h1 : ∀ y, Stable (fun x => F x y)) (h2 : ∀ x, Stable (F x))
    {R : Obj U → Obj U → Prop} (e : ∀ x y, R (obj U x) (obj U y) ↔ U.holds (F x y))
    (a : Obj U) :
    ∃ b : Obj U, (∀ y ∈ b, ∃ x ∈ a, R x y) ∧
      ∀ x ∈ a, (∃ y, R x y) → ∃ y ∈ b, R x y := by
  obtain ⟨X,rfl⟩ := onto U a
  choose g hg using fun i : X.idx => Raw.maximum (F (X.item i)) (h2 _)
  let B : Name A := .sup X.idx g (fun i => X.weight i ⊓ F (X.item i) (g i))
  refine ⟨obj U B,?_,?_⟩
  · intro y hy
    obtain ⟨z,rfl⟩ := onto U y
    refine (exists_mem U X (h1 z) (Q := fun x => R x (obj U z)) (fun x => e x z)).mpr
      (U.up (iSup_le fun i => le_iSup_of_le i ?_) hy)
    change X.weight i ⊓ F (X.item i) (g i) ⊓ beq z (g i) ≤ _
    exact le_inf (inf_le_left.trans inf_le_left)
      ((h2 _).move (revN inf_le_right) (inf_le_left.trans inf_le_right))
  · intro x hx he
    obtain ⟨z,rfl⟩ := onto U x
    obtain ⟨y,hy⟩ := he
    obtain ⟨t,rfl⟩ := onto U y
    have hb : mem z X ⊓ F z t ≤ ⨆ w, mem w B ⊓ F z w := by
      rw [mem,iSup_inf_eq]
      refine iSup_le fun i => le_iSup_of_le (g i) ?_
      have hq : X.weight i ⊓ beq z (X.item i) ⊓ F z t ≤ F (X.item i) (g i) :=
        ((h1 _).move (inf_le_left.trans inf_le_right) inf_le_right).trans
          ((le_iSup (F (X.item i)) t).trans_eq (hg i).symm)
      exact le_inf ((le_inf (inf_le_left.trans inf_le_left) hq).trans (entry_mem B i))
        ((h1 _).move (revN (inf_le_left.trans inf_le_right)) hq)
    obtain ⟨w,hw⟩ := (witness U ((Stable.inside B).and (h2 z))).mp
      (U.up hb (U.meet hx ((e z t).mp hy)))
    exact ⟨obj U w,((both U).mp hw).1,(e _ _).mpr ((both U).mp hw).2⟩

theorem formula_collection {n : ℕ} (f : SetFormula (n+2)) (v : Fin n → Obj U) (a : Obj U) :
    ∃ b : Obj U, (∀ y ∈ b, ∃ x ∈ a, sat U f (Fin.cons y (Fin.cons x v))) ∧
      ∀ x ∈ a, (∃ y, sat U f (Fin.cons y (Fin.cons x v))) →
        ∃ y ∈ b, sat U f (Fin.cons y (Fin.cons x v)) := by
  obtain ⟨w,rfl⟩ := parameters U v
  let F (x y : Name A) := f.eval (Fin.cons y (Fin.cons x w))
  refine collection_set U (F := F)
    (R := fun x y => sat U f (Fin.cons y (Fin.cons x (obj U ∘ w))))
    ?_ (fun x => stable_eval f (Fin.cons x w)) (fun x y => ?_) _
  · intro y x z
    refine (f.eval_context (beq x z) (Fin.cons y (Fin.cons x w))
      (Fin.cons y (Fin.cons z w)) ?_).le.trans inf_le_right
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simp [beq_refl]
    · simp
    · simp [beq_refl]
  · rw [obj_vec,obj_vec,truth]

theorem replacement {n : ℕ} (f : SetFormula (n+2)) (v : Fin n → Obj U) (a : Obj U)
    (h : ∀ x ∈ a, ∃! y, sat U f (Fin.cons y (Fin.cons x v))) :
    ∃ b : Obj U, ∀ y, y ∈ b ↔ ∃ x ∈ a, sat U f (Fin.cons y (Fin.cons x v)) := by
  obtain ⟨b,hb,hv⟩ := formula_collection U f v a
  refine ⟨b,fun y => ⟨hb y,?_⟩⟩
  rintro ⟨x,hx,he⟩
  obtain ⟨z,hz,ht⟩ := hv x hx ⟨y,he⟩
  exact (h x hx).unique ht he ▸ hz
end IU.Model1636.Extension
