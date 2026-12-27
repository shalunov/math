import CrossCollapse
/-! Recursion along actual hereditary names and along their quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P : IU11121.Forcing.Order M.toSets} {G : Set M.obj}
variable (w : WellFounded M.mem) (A : Presentation P) (g : Generic P G)

theorem child_lt {u p t : M.obj} (h : M.atPair t u p) : Relation.TransGen M.mem u t :=
  Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.single
    ((M.laws.pair_spec u p u).mpr (.inl rfl)))
    ((M.laws.pair_spec (M.singleton u) (M.pair u p) _).mpr (.inr rfl))) h

theorem extension_wf (w : WellFounded M.mem) (A : Presentation P) (g : Generic P G) :
    WellFounded (extension A g).mem := by
  constructor
  intro z
  obtain ⟨t,rfl⟩ := as_name g z
  induction t using w.transGen.induction with
  | _ t ih =>
    constructor
    intro y hy
    obtain ⟨u,p,_,e,rfl⟩ := (g.members _ _).mp hy
    exact ih _ (child_lt e)

noncomputable def value (w : WellFounded M.mem) (A : Presentation P) (g : Generic P G)
    (t : M.obj) : ZFSet.{0} := collapse (extension_wf w A g) (g.name t)

theorem val_mem (t : M.obj) (z : ZFSet.{0}) :
    z ∈ value w A g t ↔ ∃ u p, p ∈ G ∧ M.atPair t u p ∧ value w A g u = z := by
  refine (members (extension_wf w A g) (g.name t) z).trans ?_
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨u,p,b,h,rfl⟩ := (g.members _ _).mp hv
    exact ⟨u,p,b,h,rfl⟩
  · rintro ⟨u,p,b,h,rfl⟩
    exact ⟨_,(g.members _ _).mpr ⟨u,p,b,h,rfl⟩,rfl⟩

theorem val_eq (t u : M.obj) :
    value w A g t = value w A g u ↔ g.name t = g.name u :=
  ⟨fun eq => faithful (extension_wf w A g) eq,fun eq => congrArg (collapse (extension_wf w A g)) eq⟩

noncomputable def checkInclusion (A : Presentation P) (g : Generic P G) :
    Inclusion M (extension A g) where
  j := check A g
  inj := fun _ _ h => check_injective A g h
  members := old_members A g

theorem val_check {x t : M.obj} (c : Checked M A.carrier x t) :
    value w A g t = collapse w x := by
  rw [value,← check_eq A g c]
  exact collapse_inclusion w (extension_wf w A g) (checkInclusion A g) x

inductive Hereditary (P : IU11121.Forcing.Order M.toSets) : M.obj → Prop
  | node (t) (children : ∀ u p, M.atPair t u p → P.valid p) (lower : ∀ u p, M.atPair t u p → Hereditary P u) :
    Hereditary P t

variable {B : IU11121.Forcing.Order V.toSets} {H : Set V.obj}

theorem image_union (e : Inclusion M V) (x : M.obj) :
    e.j (M.sUnion x) = V.sUnion (e.j x) := by
  apply V.laws.ext
  intro t
  rw [e.members,V.laws.union_spec]
  constructor
  · rintro ⟨y,h,rfl⟩
    obtain ⟨a,u,l⟩ := (M.laws.union_spec _ _).mp h
    exact ⟨_,(e.mem _ _).mpr u,(e.mem _ _).mpr l⟩
  · rintro ⟨a,u,l⟩
    obtain ⟨b,hb,rfl⟩ := (e.members _ _).mp u
    obtain ⟨z,hz,rfl⟩ := (e.members _ _).mp l
    exact ⟨_,(M.laws.union_spec _ _).mpr ⟨_,hb,hz⟩,rfl⟩

theorem value_transfer (v : WellFounded V.mem) (C₁ : Presentation B) (k : Generic B H)
    (e : Inclusion M V) (trace : ∀ p, P.valid p → (e.j p ∈ H ↔ p ∈ G))
    {t : M.obj} (legal : Hereditary P t) :
    value v C₁ k (e.j t) = value w A g t := by
  induction legal with
  | node t children _ ih =>
    apply ZFSet.ext
    intro z
    rw [val_mem,val_mem]
    constructor
    · rintro ⟨u,p,hp,entry,rfl⟩
      obtain ⟨d,hd,h⟩ := (e.members t _).mp entry
      obtain ⟨y,_,rfl⟩ := (e.members (M.sUnion d) _).mp (by
        rw [image_union e,h]
        exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),
          (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩ : V.mem p _)
      obtain ⟨x,_,rfl⟩ := (e.members (M.sUnion d) _).mp (by
        rw [image_union e,h]
        exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),
          (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩ : V.mem u _)
      have b := (e.graph _ _ _).mp entry
      exact ⟨x,y,(trace _ (children _ _ b)).mp hp,b,(ih x y b).symm⟩
    · rintro ⟨x,y,hy,h,rfl⟩
      exact ⟨_,_,(trace _ (children _ _ h)).mpr hy,(e.graph _ _ _).mpr h,ih x y h⟩

end IU13B2.Dyadic.Cross
