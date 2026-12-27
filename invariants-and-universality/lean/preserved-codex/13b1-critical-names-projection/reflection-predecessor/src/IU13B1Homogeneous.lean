import IU13B1Measure

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M : ZFCModel.{u}} {k U d A B I R : M.obj}

theorem rows_small (h : Base M k U) (t : Homogeneous M k U)
    (l : Small M k I) (R : M.obj) :
    ∃ X, M.mem X U ∧ ConstantRows M I R X := by
  obtain ⟨d,hd,f,m,inj⟩ := l
  obtain ⟨S,q⟩ := M.relate d k (push f (M.env R))
    (fun s => ∃ i, M.atPair (s 2) i (s 0) ∧ M.atPair (s 3) i (s 1)) (by int16410)
  change M.Rel d k S (fun j x => ∃ i, M.atPair f i j ∧ M.atPair R i x) at q
  obtain ⟨X,hX,c⟩ := t _ hd S
  refine ⟨X,hX,?_⟩
  intro i hi x y hx hy
  have r (z) (hz : M.mem z X) : M.atPair S (M.app f i) z ↔ M.atPair R i z := by
    rw [q.2 _ _ (m.2 _ hi).1 (h.sets _ hX _ hz)]
    constructor
    · rintro ⟨j,p,e⟩
      exact inj _ _ (pair_domain m p).1 hi (map_at m p) ▸ e
    · exact fun e => ⟨_,(m.2 _ hi).2,e⟩
  exact (r _ hx).symm.trans ((c _ (m.2 _ hi).1 _ _ hx hy).trans (r _ hy))

theorem no_collapse (h : Base M k U) (t : Homogeneous M k U)
    (o : M.Ordinal k) : M.Card k := by
  refine ⟨o,?_⟩
  rintro d hd ⟨g,hg,i,jg⟩
  obtain ⟨f,m,inj,_⟩ := inverse hg i jg
  obtain ⟨S,q⟩ := M.relate d k (M.env f)
    (fun s => M.atPair (s 2) (s 1) (s 0)) (by int16410)
  change M.Rel d k S (fun i u => M.atPair f u i) at q
  obtain ⟨Z,hZ,s⟩ := t d hd S
  obtain ⟨a,ha,_⟩ := h.free _ hZ M.empty
  obtain ⟨b,hb,e⟩ := h.free _ hZ a
  have ak := h.sets _ hZ _ ha
  have bk := h.sets _ hZ _ hb
  have j := m.2 _ ak
  have p := (s _ j.1 _ _ ha hb).mp ((q.2 _ _ j.1 ak).mpr j.2)
  exact e (inj _ _ bk ak (map_at m ((q.2 _ _ j.1 bk).mp p)))

end IU13B1.Large
