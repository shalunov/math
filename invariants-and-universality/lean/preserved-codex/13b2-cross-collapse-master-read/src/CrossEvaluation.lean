import CrossOrdPairs
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P L T D Q R a p q x y b t u : M.obj} {G : Set M.obj}

/-- Evaluation on the actual collapsed ordered-pair graph. Indices list
exactly the active children, allowing repetitions. -/
inductive Eval (F : Set ZFSet.{0}) : ZFSet.{0} → ZFSet.{0} → Prop
  | node (x y : ZFSet.{0}) (I : Type) (arg val : I → ZFSet.{0})
      (cover : ∀ z, (∃ p ∈ F, ZFSet.pair z p ∈ x) ↔ ∃ i, arg i = z)
      (image : ∀ z, z ∈ y ↔ ∃ i, val i = z)
      (lower : ∀ i, Eval F (arg i) (val i)) : Eval F x y

theorem eval_unique {F : Set ZFSet.{0}} {x y z : ZFSet.{0}}
    (h : Eval F x y) (k : Eval F x z) : y = z := by
  induction h generalizing z with
  | node x y I a b c d _ ih =>
    cases k with
    | node _ z J u v r s l =>
      apply ZFSet.ext
      intro w
      rw [d,s]
      constructor
      · rintro ⟨i,rfl⟩
        obtain ⟨j,e⟩ := (r _).mp ((c _).mpr ⟨i,rfl⟩)
        exact ⟨j,(ih i (e ▸ l j)).symm⟩
      · rintro ⟨j,rfl⟩
        obtain ⟨i,e⟩ := (c _).mp ((r _).mpr ⟨j,rfl⟩)
        exact ⟨i,ih i (e.symm ▸ l j)⟩

variable {S : IU11121.Forcing.Order M.toSets}
inductive ProperName (S : IU11121.Forcing.Order M.toSets) : M.obj → Prop
  | node (t : M.obj) (entries : ∀ z, M.mem z t → ∃ u p, z = M.ordered u p)
      (valid : ∀ u p, M.atPair t u p → S.valid p)
      (child : ∀ u p, M.atPair t u p → ProperName S u) : ProperName S t

theorem ProperName.legal (h : ProperName S t) : Hereditary S t := by
  induction h with
  | node t _ v _ ih => exact .node t v ih

theorem ProperName.flat (w : WellFounded M.mem) (h : ProperName S t) (o : M.Ordinal t) :
    t = M.empty := by
  apply M.laws.ext
  intro z
  refine ⟨?_,fun k => (M.laws.empty_spec _ k).elim⟩
  intro k
  cases h with
  | node _ e _ _ =>
    obtain ⟨u,p,b⟩ := e _ (ordinal_zero w o k)
    have m : M.mem (M.singleton u) (M.ordered u p) := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
    exact (M.laws.empty_spec _ (b.symm ▸ m)).elim

theorem eval_image (w : WellFounded M.mem) (B : Presentation S) (g : Generic S G)
    (j : M.obj → ZFSet.{0}) (edges : ∀ x y, j (M.ordered x y) = ZFSet.pair (j x) (j y))
    (children : ∀ t, ProperName S t → ∀ z, z ∈ j t ↔ ∃ u, M.mem u t ∧ j u = z)
    (same : ∀ p, S.valid p → j p = collapse w p) (h : ProperName S t) :
    Eval (collapse w '' G) (j t) (value w B g t) := by
  induction h with
  | node t e v l ih =>
    let I := {i : M.obj × M.obj // i.2 ∈ G ∧ M.atPair t i.1 i.2}
    refine .node _ _ I (fun i => j i.val.1) (fun i => value w B g i.val.1) ?_ ?_
      (fun i => ih _ _ i.property.2)
    · intro z
      constructor
      · rintro ⟨_,⟨p,hp,rfl⟩,m⟩
        obtain ⟨a,ha,b⟩ := (children t (.node t e v l) _).mp m
        obtain ⟨u,q,rfl⟩ := e _ ha
        rw [edges,same q (v _ _ ha),ZFSet.pair_inj] at b
        have eq := faithful w b.2
        subst q
        exact ⟨⟨(u,p),hp,ha⟩,b.1⟩
      · rintro ⟨⟨⟨u,p⟩,hp,k⟩,rfl⟩
        exact ⟨_,⟨p,hp,rfl⟩,(children _ (.node t e v l) _).mpr
          ⟨_,k,by rw [edges,same p (v _ _ k)]⟩⟩
    · intro z
      exact (val_mem w B g _ _).trans
        ⟨fun ⟨u,p,hp,k,r⟩ => ⟨⟨(u,p),hp,k⟩,r⟩,fun ⟨i,r⟩ => ⟨_,_,i.property.1,i.property.2,r⟩⟩

end IU13B2.Dyadic.Cross
