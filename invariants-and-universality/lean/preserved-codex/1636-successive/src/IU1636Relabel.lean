import IU1636Bijection

/-! Relabel the actual Fσ real-valued decoder by a single bijection.
The same r is used on both inputs and the output, and each label is
chosen simultaneously for every site that uses it. -/
noncomputable section
namespace IU.Model1636.Steps
open Cardinal IU1631 IU1632 IU1633 RealCount IU1633.Names EastonBV
variable {A : Type} [CompleteBooleanAlgebra A]

def reindex (r : Labels → RealName A) (hr : Bijection r) (x : RealName A) :
    Index A Labels where
  piece i := coincide x (r i)
  total := hr.2 x
  apart := by
    intro i j h
    apply disjoint_iff.mpr
    exact hr.1 i j h _ fun n =>
      ((below.mp (show coincide x (r i) ⊓ coincide x (r j) ≤ coincide x (r i) from
        inf_le_left)) n).symm.trans ((below.mp inf_le_right) n)

def LabeledSquare (W : Name A) : Prop :=
  ∃ (r : Labels → RealName A) (H : Square → Index A Labels),
    Bijection r ∧
    (∀ z, realOfColor r (H z) = readRows (test W) (fun k => r (z k))) ∧
    ∀ t : Square → Index A Labels, ∃ a : Fin 2 → Labels → Index A Labels,
      ∀ x z : Square, ∀ b,
        (⨅ k, (a k (x k)).piece (z k)) ⊓ (t x).piece b ≤ (H z).piece b

theorem relabel {W : Name A} (h : RealList A) (hl : Lower A lam)
    (hw : NamedDecoder W) : LabeledSquare W := by
  obtain ⟨r,hr⟩ := bijection h hl
  let R (x : Fin 2 → RealName A) := readRows (test W) x
  have he : LocalTable R := (all_reals h hw).1
  let H (z : Square) := reindex r hr (R (fun k => r (z k)))
  refine ⟨r,H,hr,fun z => funext fun n => ?_,fun t => ?_⟩
  · refine by_cases_index (H z) fun i => ?_
    exact (realOfColor_at r (H z) i le_rfl n).trans
      ((below.mp (show (H z).piece i ≤ coincide (R (fun k => r (z k))) (r i) from le_rfl)) n).symm
  · obtain ⟨g,hg⟩ := hw.2.2.2.2 (fun x => realOfColor r (t x))
    let a (k : Fin 2) (y : Labels) := reindex r hr (g k y)
    refine ⟨a,fun x z b => ?_⟩
    let p := (⨅ k, (a k (x k)).piece (z k)) ⊓ (t x).piece b
    have ha (k : Fin 2) : Agree p (r (z k)) (g k (axis k x)) := by
      have hu : p ≤ (a k (x k)).piece (z k) := inf_le_left.trans (iInf_le _ k)
      exact fun n => ((below.mp hu) n).symm
    have ht : Agree p (R (fun k => g k (axis k x))) (r b) := by
      unfold R
      rw [← hg x]
      exact realOfColor_at _ _ _ inf_le_right
    exact below.mpr (agree_trans (he p _ _ ha) ht)

theorem square_from_relabel {P : Type} [Preorder P] {W : Name (EastonGround.PosetRO P)}
    (h : LabeledSquare W) : ColorSquare P Labels Labels := by
  obtain ⟨_,H,_,_,hh⟩ := h
  let duo (i j : Labels) (k : Fin 2) := if k = 0 then i else j
  refine ⟨fun i j => H (duo i j),fun t => ?_⟩
  obtain ⟨a,ha⟩ := hh (fun x => t (x 0) (x 1))
  refine ⟨a 0,a 1,fun x y i j b => le_trans
    (le_inf (le_iInf fun k => ?_) inf_le_right) (ha (duo x y) (duo i j) b)⟩
  fin_cases k
  · exact inf_le_left.trans inf_le_left
  · exact inf_le_left.trans inf_le_right
end IU.Model1636.Steps
