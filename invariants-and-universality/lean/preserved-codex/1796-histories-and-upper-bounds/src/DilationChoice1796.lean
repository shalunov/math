import ProductRows1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q T U n : M.obj} {r s : Radius M}

def NearPower (M : ZFCModel.{0}) (Q U i j n : M.obj) :=
  ∃ a F d, M.mem a Q ∧ M.atPair U a F ∧ M.atPair F n d ∧
    Ground.Below M i a ∧ ¬Ground.Below M a i ∧ Ground.Below M d j ∧ ¬Ground.Below M j d

theorem Tables.near (e : Tables M Q T U) (hn : M.mem n M.omega) :
    NearPower M Q U (frac (unitRadius M)) (frac r) n ↔
      ∃ a d, Strict (unitRadius M) a ∧ raised M U a n = frac d ∧ Strict d r := by
  obtain ⟨_,_,m⟩ := e.pow.2.1
  constructor
  · rintro ⟨a,F,d,k,l,v,a1,a2,b1,b2⟩
    obtain ⟨x,rfl⟩ := (e.base _).mp k
    rw [← map_at m l] at v
    obtain ⟨y,rfl⟩ := (e.base _).mp (pair_domain (e.pow.row e.base x) v).2
    exact ⟨x,y,⟨below_iff.mp a1,fun h => a2 (below_iff.mpr h)⟩,
      map_at (e.pow.row e.base x) v,⟨below_iff.mp b1,fun h => b2 (below_iff.mpr h)⟩⟩
  · rintro ⟨x,y,h,i,j⟩
    exact ⟨_,_,_,e.base.has x,(m.2 _ (e.base.has x)).2,e.pair hn i,
      below_iff.mpr h.1,fun u => h.2 (below_iff.mp u),below_iff.mpr j.1,fun u => j.2 (below_iff.mp u)⟩

/-- Even for n outside the externally standard initial segment we
    can choose an internal rational t > 1 with t^n < r. -/
theorem Tables.dilation (e : Tables M Q T U) (hn : M.mem n M.omega)
    (hr : Strict (unitRadius M) r) :
    ∃ a d, Strict (unitRadius M) a ∧ raised M U a n = frac d ∧ Strict d r := by
  have aux : ∀ k, M.mem k M.omega → NearPower M Q U (frac (unitRadius M)) (frac r) k := by
    refine M.induct (push Q (push U (push (frac (unitRadius M)) (M.env (frac r)))))
      (fun h => NearPower M (h 1) (h 2) (h 3) (h 4) (h 0))
      (by unfold NearPower
          repeat first | apply dBelow | apply D.atom | apply D.atPair | apply D.both |
            apply D.some | apply D.neg)
      ((e.near M.laws.infinity.1.1).mpr ⟨r,_,hr,e.zero r,hr⟩) ?_
    intro k hk m
    obtain ⟨a,d,h,v,l⟩ := (e.near (r := r) hk).mp m
    obtain ⟨b,c,w,g,j⟩ := factor_between l
    have both : ∃ t, Strict (unitRadius M) t ∧ t.le a ∧ t.le b := by
      rcases radius_le_total a b with p|p
      · exact ⟨a,h,radius_self _,p⟩
      · exact ⟨b,w,p,radius_self _⟩
    obtain ⟨t,z,o,p⟩ := both
    have ky := M.laws.infinity.1.2 _ hk
    obtain ⟨x,u⟩ := e.value t hk
    obtain ⟨y,q⟩ := e.value t ky
    exact (e.near ky).mpr ⟨t,y,z,q,j.left
      ((e.pow.step e.base hk u q).monotone g p (e.compare o hk u v))⟩
  exact (e.near hn).mp (aux n hn)

end IU1796.History
