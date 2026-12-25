import Coding

/-! Rooted trees with edge colours and unary labels as structures on ℕ. -/

namespace SingleRows
open FirstOrder

abbrev Trail (I : Type) := List (I × ℕ × ℕ)

variable {I J : Type}

def Edge (i : I) (s t : Trail I) : Prop := ∃ p : ℕ × ℕ, t = (i,p) :: s

def TreeIso (a b : Trail I → J → Prop) : Prop :=
  ∃ e : Trail I ≃ Trail I, e [] = [] ∧
    (∀ i s t, Edge i s t ↔ Edge i (e s) (e t)) ∧ ∀ s j, a s j ↔ b (e s) j

/-- The extra unary predicate marks the root. -/
def treeLang (I J : Type) : Language.{0,0} :=
  ⟨fun _ => Empty, fun k => match k with
    | 1 => Option J
    | 2 => I
    | _ => Empty⟩

instance treeFunctions (k : ℕ) : Countable ((treeLang I J).Functions k) :=
  inferInstanceAs (Countable Empty)

instance treeRelations [Countable I] [Countable J] (k : ℕ) :
    Countable ((treeLang I J).Relations k) := by
  match k with
  | 0 => exact inferInstanceAs (Countable Empty)
  | 1 => exact inferInstanceAs (Countable (Option J))
  | 2 => exact inferInstanceAs (Countable I)
  | _ + 3 => exact inferInstanceAs (Countable Empty)

theorem treeLanguage_countable [Countable I] [Countable J] :
    Countable ((Σ k, (treeLang I J).Functions k) ⊕ (Σ k, (treeLang I J).Relations k)) :=
  inferInstance

variable [Countable I] [Nonempty I]

noncomputable def trailNumber (I : Type) [Countable I] [Nonempty I] : Trail I ≃ ℕ :=
  Classical.choice (Cardinal.eq.mp ((Cardinal.mk_eq_aleph0 _).trans Cardinal.mk_nat.symm))

@[instance_reducible]
noncomputable def treeModel (a : Trail I → J → Prop) : (treeLang I J).Structure ℕ where
  funMap := fun f => Empty.elim f
  RelMap := fun {k} => match k with
    | 0 => fun r => Empty.elim r
    | 1 => fun r u => match (r : Option J) with
      | none => (trailNumber I).symm (u 0) = []
      | some j => a ((trailNumber I).symm (u 0)) j
    | 2 => fun i u => Edge i ((trailNumber I).symm (u 0)) ((trailNumber I).symm (u 1))
    | _ + 3 => fun r => Empty.elim r

theorem tree_iff (a b : Trail I → J → Prop) :
    Nonempty (Iso (treeModel a) (treeModel b)) ↔ TreeIso a b := by
  let d := trailNumber I
  constructor
  · rintro ⟨f⟩
    let e := (d.trans (@Language.Equiv.toEquiv _ _ _ (treeModel a) (treeModel b) f)).trans d.symm
    refine ⟨e, ?_, ?_, ?_⟩
    · have r := @Language.Equiv.map_rel' _ _ _ (treeModel a) (treeModel b) f 1 (none : Option J) (fun _ => d [])
      change (e [] = [] ↔ d.symm (d []) = []) at r
      exact r.mpr (d.symm_apply_apply _)
    · intro i s t
      have r := @Language.Equiv.map_rel' _ _ _ (treeModel a) (treeModel b) f 2 i (fun k => if k = 0 then d s else d t)
      change (Edge i (e s) (e t) ↔ Edge i (d.symm (d s)) (d.symm (d t))) at r
      rw [d.symm_apply_apply, d.symm_apply_apply] at r
      exact r.symm
    · intro s j
      have r := @Language.Equiv.map_rel' _ _ _ (treeModel a) (treeModel b) f 1 (some j) (fun _ => d s)
      change (b (e s) j ↔ a (d.symm (d s)) j) at r
      rw [d.symm_apply_apply] at r
      exact r.symm
  · rintro ⟨e, root, edge, label⟩
    let f := (d.symm.trans e).trans d
    have eq (n : ℕ) : d.symm (f n) = e (d.symm n) := d.symm_apply_apply _
    refine ⟨@Language.Equiv.mk _ _ _ (treeModel a) (treeModel b) f (fun {_} h => Empty.elim h) ?_⟩
    intro k
    match k with
    | 0 => exact fun h => Empty.elim h
    | 1 =>
      intro r u
      change Option J at r
      cases r with
      | none =>
        change d.symm (f (u 0)) = [] ↔ d.symm (u 0) = []
        rw [eq, ← root, e.injective.eq_iff, root]
      | some j =>
        change b (d.symm (f (u 0))) j ↔ a (d.symm (u 0)) j
        rw [eq]
        exact (label _ _).symm
    | 2 =>
      intro i u
      change Edge i (d.symm (f (u 0))) (d.symm (f (u 1))) ↔
        Edge i (d.symm (u 0)) (d.symm (u 1))
      rw [eq,eq]
      exact (edge _ _ _).symm
    | _ + 3 => exact fun h => Empty.elim h

theorem tree_reading {X : Type*} [MeasurableSpace X] {F : X → Trail I → J → Prop}
    (h : ∀ s j, MeasurableSet {x | F x s j}) : Reading (fun x => treeModel (F x)) := by
  unfold Reading
  refine Measurable.prodMk (measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun f =>
    Empty.elim f) (measurable_pi_iff.mpr fun k => ?_)
  match k with
  | 0 => exact measurable_pi_iff.mpr fun r => Empty.elim r
  | 1 =>
    refine measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun u => ?_
    change Option J at j
    cases j with
    | none =>
      change Measurable fun _ : X => (trailNumber I).symm (u 0) = []
      exact measurable_const
    | some j => exact measurableSet_setOfPred.mp (h _ j)
  | 2 =>
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun u => ?_
    change Measurable fun _ : X => Edge i ((trailNumber I).symm (u 0)) ((trailNumber I).symm (u 1))
    exact measurable_const
  | _ + 3 => exact measurable_pi_iff.mpr fun r => Empty.elim r

end SingleRows
