import RelayExtenderRankRosterNative
set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

def SupportMap (V : ZFCModel.{0}) (f D A : V.obj) :=
  (∀ p, V.mem p f → ∃ i a, V.mem i D ∧ V.mem a A ∧ p = V.ordered i a) ∧
  (∀ i, V.mem i D → ∃ a, V.mem a A ∧ V.atPair f i a ∧
    ∀ b, V.mem b A → V.atPair f i b → b = a)

theorem supportMap_iff {V : ZFCModel.{0}} {f D A : V.obj} :
    SupportMap V f D A ↔ V.Map f D A := by
  constructor
  · intro h
    have r : V.Rel D A f (V.atPair f) := ⟨h.1,fun _ _ _ _ => Iff.rfl⟩
    exact (r.map h.2).1
  · intro h
    refine ⟨?_,fun i hi => ⟨_,(h.2 _ hi).1,(h.2 _ hi).2,fun _ _ p => (map_at h p).symm⟩⟩
    intro p pp
    obtain ⟨x,hx,rfl⟩ := h.1 _ pp
    exact ⟨x,_,hx,(h.2 _ hx).1,rfl⟩

def SupportStock (V : ZFCModel.{0}) (n κ D : V.obj) :=
  ∀ f, V.mem f D ↔ SupportMap V f n κ

/-- One in-model family of all complete finite support stocks, at all
internal lengths n<ω. Each whole powerset is in the same Vδ, so it can
be mounted on one Woodin-strength embedding, not one per length. -/
theorem all_finite_support_stocks {V : ZFCModel.{0}} {δ W κ : V.obj}
    (i : Inaccessible V δ) (h : levels V δ W) (k : V.mem κ δ) :
    ∃ F C, V.Map F V.omega (V.app W δ) ∧
      (∀ n, V.mem n V.omega → SupportStock V n κ (V.app F n)) ∧
      (∀ D, V.mem D C ↔ ∃ n, V.mem n V.omega ∧ D = V.app F n) ∧
      (∀ D, V.mem D C → V.mem (V.power D) (V.app W δ)) := by
  obtain ⟨F,f⟩ := V.relate V.omega (V.app W δ) (V.env κ)
    (fun s => SupportStock V (s 0) (s 2) (s 1)) (by unfold SupportStock SupportMap; sets16410)
  change V.Rel V.omega (V.app W δ) F (fun n D => SupportStock V n κ D) at f
  obtain ⟨m,rows⟩ := f.map (by
    intro n nn
    obtain ⟨D,hd,_,ds⟩ := ordinal_extender_support_stock i h k nn
    have st : SupportStock V n κ D := fun x => (ds x).trans supportMap_iff.symm
    refine ⟨D,hd,st,?_⟩
    intro B _ b
    exact V.laws.ext _ _ (fun x => (b _).trans (st _).symm))
  obtain ⟨C,c⟩ := V.cut (V.app W δ) (V.env F)
    (fun s => ∃ n, V.atPair (s 1) n (s 0)) (by sets16410)
  change ∀ x, V.mem x C ↔ V.mem x (V.app W δ) ∧ ∃ n, V.atPair F n x at c
  have cc : ∀ D, V.mem D C ↔ ∃ n, V.mem n V.omega ∧ D = V.app F n := by
    intro x
    refine ⟨?_,?_⟩
    · intro hx
      obtain ⟨_,n,z⟩ := (c _).mp hx
      exact ⟨n,(pair_domain m z).1,(map_at m z).symm⟩
    · rintro ⟨n,nn,rfl⟩
      exact (c _).mpr ⟨(m.2 _ nn).1,n,(m.2 _ nn).2⟩
  refine ⟨F,C,m,rows,cc,?_⟩
  intro n nc
  exact rank_limit_power_closed h i.1.1 (inaccessible_no_last_rank i) ((c _).mp nc).1

end IU13B2.Dyadic.InternalTree.Loom
