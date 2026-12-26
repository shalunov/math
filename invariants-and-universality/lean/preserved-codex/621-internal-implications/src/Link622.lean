import Table621

open IU16410 IU823FO IU622F
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
universe u
namespace IU621.Fusion
variable {M : Model.{u}} {x y a b f F C P W n : M.obj}

theorem prefixes (h : ZF M.toSets) (mx : M.Map x M.omega M.two) (my : M.Map y M.omega M.two)
    (ex : Support M.toSets x a) (ey : Support M.toSets y b) (hn : M.mem n M.omega) :
    IU622.Agree (native M) x y n ↔ Near M.toSets a n b := by
  constructor
  · intro t i hi
    have v := h.omegaTrans _ hn _ hi
    exact (ex.agree ey h mx my v).mp
      (h.map_eval my ((t _ hi _).mp (mx.2 _ v).2)).2.symm
  · intro t i hi k
    have v := h.omegaTrans _ hn _ hi
    have e := (ex.agree ey h mx my v).mpr (t _ hi)
    change M.atPair x i k ↔ M.atPair y i k
    rw [h.edge_iff mx,h.edge_iff my,e]

theorem copyOnSupports (h : ZF M.toSets) (hc : IU611.Cantor M.toSets C)
    (cf : Cover M.toSets (Cantor M.toSets) F)
    (test : ∀ m j w : N M, Cell W m j w ↔ PassTwo M F m j w)
    (copy : IU622.CantorCopy (native M) C P) (g : Generic M W P) :
    ∃ j, ContinuousCopy M.toSets (Cantor M.toSets) j ∧
      ∀ a b, M.mem a (Cantor M.toSets) → M.mem b (Cantor M.toSets) → a ≠ b →
      ∀ i, M.mem i M.omega → ¬ M.atPair (M.app F i) (M.app j a) (M.app j b) := by
  obtain ⟨p,⟨m,pi,cont⟩,im⟩ := copy
  have mp := (graphEq h).mp m
  have inj : M.InjOn p C := by
    intro a b ha hb e
    apply pi _ _ ha hb
    change read M p a = read M p b
    rw [readEq h mp ha,readEq h mp hb,e]
  obtain ⟨l,ml,li,lo',sup,_⟩ := h.binaryBridge hc
  obtain ⟨r,mr,rev⟩ := h.graph (Cantor M.toSets) C (R := fun a x => M.atPair l x a)
    (fun D _ _ u v => Ctx.edge h (D.const l) v u) (by
      intro a ha
      obtain ⟨x,hx,e⟩ := lo' _ ha
      exact ⟨x,hx,(h.edge_iff ml _ _).mpr ⟨hx,e⟩,
        fun _ hy t => li _ _ hy hx ((h.map_eval ml t).2.trans e.symm)⟩)
  have right (a) (ha : M.mem a (Cantor M.toSets)) := (h.map_eval ml (rev _ ha)).2
  have source (a) (ha : M.mem a (Cantor M.toSets)) :
      Support M.toSets (M.app r a) a := by
    have e := sup _ (mr.2 _ ha).1
    rw [right _ ha] at e
    exact e
  obtain ⟨k,mk,ek⟩ := h.comp mr mp
  obtain ⟨j,mj,ej⟩ := h.comp mk ml
  have value (a) (ha : M.mem a (Cantor M.toSets)) :
      read M p (M.app r a) = M.app k a := (readEq h mp (mr.2 _ ha).1).trans (ek a ha).symm
  have range (a) (ha : M.mem a (Cantor M.toSets)) : M.mem (M.app k a) P :=
    (im _).mpr ⟨_,(mr.2 _ ha).1,value _ ha⟩
  have output (a) (ha : M.mem a (Cantor M.toSets)) :
      Support M.toSets (M.app k a) (M.app j a) := by
    rw [ej _ ha]
    exact sup _ (mk.2 _ ha).1
  have ki : M.InjOn k (Cantor M.toSets) := by
    intro a b ha hb e
    rw [ek _ ha,ek _ hb] at e
    have v := inj _ _ (mr.2 _ ha).1 (mr.2 _ hb).1 e
    exact (right _ ha).symm.trans ((congrArg (M.app l) v).trans (right _ hb))
  refine ⟨j,⟨mj,?_,?_⟩,?_⟩
  · intro a b ha hb e
    rw [ej _ ha,ej _ hb] at e
    exact ki _ _ ha hb (li _ _ (mk.2 _ ha).1 (mk.2 _ hb).1 e)
  · intro a n ha hn
    obtain ⟨d,hd,u⟩ := cont _ (mr.2 _ ha).1 n hn
    refine ⟨d,hd,?_⟩
    intro b hb ab
    have near := (prefixes h ((hc _).mp (mr.2 _ ha).1) ((hc _).mp (mr.2 _ hb).1)
      (source _ ha) (source _ hb) hd).mpr ab
    have e := u _ (mr.2 _ hb).1 near
    change IU622.Agree (native M) (read M p (M.app r a)) (read M p (M.app r b)) n at e
    rw [value _ ha,value _ hb] at e
    exact (prefixes h ((hc _).mp (mk.2 _ ha).1) ((hc _).mp (mk.2 _ hb).1)
      (output _ ha) (output _ hb) hn).mp e
  · intro a b ha hb ne
    exact avoid h cf test g (range _ ha) (range _ hb) (fun e => ne (ki _ _ ha hb e))
      ((hc _).mp (mk.2 _ ha).1) ((hc _).mp (mk.2 _ hb).1) (mj.2 _ ha).1 (mj.2 _ hb).1
      (output _ ha) (output _ hb)

theorem tableCopy (h : ZF M.toSets) (hc : IU611.Cantor M.toSets C) : BinaryCopy M.toSets := by
  intro F cf
  obtain ⟨W,e⟩ := twoTable h F
  have dense := tableDense h cf e
  have dom : CantorDomain M C := fun x => (hc x).trans (graphEq h).symm
  obtain ⟨P,c,g⟩ := IU622F.mycielski dom dense
  exact copyOnSupports h hc cf e c g

end IU621.Fusion

namespace IU621
variable {M : Sets.{u}} [iu : IU611.ZF M]

def membershipModel (M : Sets.{u}) [u' : IU611.ZF M] : IU823FO.Model.{u} :=
  ⟨M,u'.ext,u'.empty_spec,u'.pair_spec,u'.union_spec,u'.power_spec,u'.infinity,
    u'.foundation,u'.separation,u'.replacement⟩

theorem sharedBinary (M : Sets.{u}) [iu : IU611.ZF M] : BinaryCopy M := by
  obtain ⟨c,hc⟩ := IU611.powerMaps M.omega M.two
  exact Fusion.tableCopy (M := membershipModel M) (C := c) (from611 M) hc

theorem perfectFusion (M : Sets.{u}) [iu : IU611.ZF M] : Mycielski M :=
  (from611 M).binaryToMycielski (sharedBinary M)
end IU621
