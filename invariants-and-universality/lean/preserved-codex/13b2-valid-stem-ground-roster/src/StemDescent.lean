import StemAbsolute
/-! Take the range of the decoded relation by Separation, then reflect
the actual roster condition. No antichain predicate is reflected here. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.StemCode
variable {V : ZFCModel.{0}}

variable {Q D R : V.obj} {G : Set V.obj} (g : Generic (first V) G)

theorem range_descends {U : (Ext g).obj} (s : (Ext g).sub U ((emb g).j Q))
    (a : Roster (Ext g) U ((emb g).j R)) :
    ∃ D, V.sub D Q ∧ (emb g).j D = U ∧
      ∀ x, V.mem x D ↔ ∃ i, V.mem i V.omega ∧ V.atPair R i x := by
  let e := emb g
  obtain ⟨D,h⟩ := V.cut Q (push V.omega (V.env R))
    (fun t => ∃ i, V.mem i (t 1) ∧ V.atPair (t 2) i (t 0)) (by int16410)
  change ∀ x, V.mem x D ↔ V.mem x Q ∧ ∃ i, V.mem i V.omega ∧ V.atPair R i x at h
  have p (x) : (Ext g).mem (e.j x) U ↔ ∃ i, V.mem i V.omega ∧ V.atPair R i x :=
    (a.range_eq _).trans (transferEx e (X := V.omega) (fun i => e.graph R i x))
  have b (x) : V.mem x D ↔ (Ext g).mem (e.j x) U :=
    (h _).trans ⟨fun c => (p _).mpr c.2,fun c => ⟨(e.mem _ _).mp (s _ c),(p _).mp c⟩⟩
  refine ⟨D,fun _ w => ((h _).mp w).1,?_,fun x => (b x).trans (p x)⟩
  apply (Ext g).laws.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := (e.members _ _).mp hz
    exact (b _).mp hx
  · intro hz
    obtain ⟨x,_,rfl⟩ := (e.members _ _).mp (s _ hz)
    exact (e.mem _ _).mpr ((b _).mpr hz)

theorem reflect_roster {P : V.obj → V.obj → Prop}
    (pairs : V.Rel V.omega Q R P)
    (a : Roster (Ext g) ((emb g).j D) ((emb g).j R)) : Roster V D R := by
  let e := emb g
  rcases a with ⟨h,k⟩ | ⟨m,o⟩
  · exact .inl ⟨e.inj _ _ (h.trans (lift_empty e).symm),e.inj _ _ (k.trans (lift_empty e).symm)⟩
  have rel : V.Rel V.omega D R (V.atPair R) := by
    refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
    intro z hz
    obtain ⟨i,q,hi,_,rfl⟩ := pairs.1 _ hz
    have a := (e.graph R i q).mpr hz
    exact ⟨_,_,hi,(e.mem _ _).mp (pair_domain m a).2,rfl⟩
  have b : V.Map R V.omega D := by
    refine (rel.map ?_).1
    intro i hi
    obtain ⟨u,v⟩ := m.2 (e.j i) ((e.mem _ _).mpr hi)
    obtain ⟨x,hx,l⟩ := (e.members _ _).mp u
    refine ⟨_,hx,(e.graph _ _ _).mp (l.symm ▸ v),?_⟩
    intro y _ p
    exact e.inj _ _ ((map_at m ((e.graph _ _ _).mpr p)).symm.trans l.symm)
  refine .inr ⟨b,?_⟩
  intro x hx
  obtain ⟨u,hu,l⟩ := o _ ((e.mem _ _).mpr hx)
  obtain ⟨i,hi,rfl⟩ := (e.members V.omega _).mp hu
  exact ⟨i,hi,e.inj _ _ ((lift_app e b hi).symm.trans l)⟩

end IU13B2.Dyadic.StemCode
