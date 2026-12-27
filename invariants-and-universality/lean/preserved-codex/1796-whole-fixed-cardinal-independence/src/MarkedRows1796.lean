import RowVector1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {G H : GroupCode M} {W a F T U P n r b x d : M.obj}

theorem marked_small (p : BasisGroup G H W a F) (l : Blocks M T U P W)
    (hn : M.mem n M.omega) (u : M.atPair (M.app T n) r b)
    (hx : M.mem x H.carrier) (v : VectorAt M G.id a n k r x)
    (bd : M.sub d n) (bit : M.mem k (M.app U b)) : NearRows M T U d H.id x := by
  have agrees {m j w} (hm : M.mem m M.omega) (hw : M.mem w M.K) (hj : M.mem j M.omega)
      (e : M.app x (site M m w j) = G.id) : AgreeAt M H.id x m w j :=
    (agree_at (p.map _ H.unit_mem) (p.map _ hx) (l.hit hm hw hj)).mpr
      ((p.unit _ (l.hit hm hw hj)).trans e.symm)
  constructor
  · intro m j w hm hj hw md
    apply agrees hm hw hj
    apply byContradiction
    intro no
    obtain ⟨rfl,_⟩ := v.support _ _ _ hm hw hj no
    exact not_self _ _ (bd _ md)
  intro m j E s c A hm hj e f g no
  have q := l.row hm e f
  rw [← map_at l.bits g] at no
  rw [← (l.ranks _ hm).2.2 _ e] at f
  by_cases bad : ∃ i w, M.atPair s i w ∧ M.app x (site M m w j) ≠ G.id
  · obtain ⟨i,w,iw,h⟩ := bad
    obtain ⟨rfl,rfl,z⟩ := v.support _ _ _ hm (pair_domain q.1.1 iw).2 hj h
    refine ⟨_,fits_single bd i,?_⟩
    intro o y oy t
    have hy := (pair_domain q.1.1 oy).2
    apply agrees hn hy hj
    apply byContradiction
    intro h'
    have z' := (v.support _ _ _ hn hy hj h').2.2
    rcases (l.ranks _ hn).2.1.2.2.1 _ _ _ _ _ _ u f z ⟨i,iw⟩ z' ⟨o,oy⟩ with rfl|⟨_,eq⟩
    · apply t
      exact (singleton_read _ _ _).mpr (q.1.2 _ _ (pair_domain q.1.1 oy).1
        (pair_domain q.1.1 iw).1 ((map_at q.1.1 oy).trans (map_at q.1.1 iw).symm))
    exact no (eq ▸ bit)
  exact ⟨_,fits_empty _ _ _,fun i w h _ =>
    agrees hm (pair_domain q.1.1 h).2 hj (byContradiction fun a => bad ⟨i,w,h,a⟩)⟩

theorem unmarked_large (p : BasisGroup G H W a F) (l : Blocks M T U P W)
    (ne : a ≠ G.id) (hn : M.mem n M.omega) (hn' : M.mem M.empty n)
    (u : M.atPair (M.app T n) r b) (hk : M.mem k M.omega)
    (hx : M.mem x H.carrier) (v : VectorAt M G.id a n k r x)
    (h : NearRows M T U M.two H.id x) : M.mem k (M.app U b) := by
  apply byContradiction
  intro no
  have y := l.ranks _ hn
  obtain ⟨⟨m,_⟩,hb⟩ := y.2.1.row u
  obtain ⟨S,f,s⟩ := h.2 _ _ _ _ _ _ hn hk y.1 u (l.bits.2 _ hb).2 no
  refine cannot_fit hn hn' ?_ f
  intro i hi
  apply byContradiction
  intro q
  have j := l.hit hn (m.2 _ hi).1 hk
  have z := (agree_at (p.map _ H.unit_mem) (p.map _ hx) j).mp (s _ _ (m.2 _ hi).2 q)
  exact ne ((v.on _ hi).symm.trans (z.symm.trans (p.unit _ j)))

end IU1796.Lower
