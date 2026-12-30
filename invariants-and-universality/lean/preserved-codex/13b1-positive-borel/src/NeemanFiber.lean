import NeemanPrefixes
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6800000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {κ Λ F K s n C i A D : M.obj}

/-- Build the literal sequence of finite-prefix tests. A witness for
a prefix is a restriction of one and the same input sequence. -/
theorem cylinder_fiber (table : Cylinders M κ Λ F K) (cc : CountablyComplete M κ Λ K) :
    PairFiber M κ Λ F := by
  intro l B s ml ms seq
  obtain ⟨C,u,mu,pat⟩ := pattern_sequence M κ s
  have hit n (nw : M.mem n M.omega) :
      ∃ Y, M.atPair K (M.ordered n (M.app u n)) Y ∧ PrefixIn M Λ l n Y := by
    obtain ⟨t,mt,sub⟩ := IU13B.ModelBT.Wadge.restrict_map ml (M.omega_ord.1 _ nw)
    by_cases step : ∃ i, M.mem i M.omega ∧ n = M.succ (M.succ i)
    · obtain ⟨i,iw,rfl⟩ := step
      obtain ⟨Z,e,z⟩ := seq i iw
      obtain ⟨Y,y,g⟩ := table.step _ _ _ _ iw e ((pat _ nw).last ms iw)
      have j := at_top M (M.succ i)
      have k := below_top (at_top M i)
      have r := mt.2 _ j
      have p := mt.2 _ k
      refine ⟨_,y,t,mt,sub,(g _).mpr ⟨mt,_,_,r.2,p.2,?_⟩⟩
      rw [←map_at ml (sub _ r.2),←map_at ml (sub _ p.2)]
      exact z
    have code : codes M n κ (M.app u n) := by
      intro a
      rw [pat n nw]
      exact ⟨And.left,fun m => ⟨m,fun i iw _ e h => (step ⟨i,iw,by rwa [e] at h⟩).elim⟩⟩
    obtain ⟨Y,v,c⟩ := table.base _ _ nw step code
    exact ⟨_,v,t,mt,sub,(c _).mpr mt⟩
  obtain ⟨v,m,k⟩ := cc _ _ _ mu ml hit
  refine ⟨v,m,?_⟩
  intro i iw
  have nw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ iw)
  obtain ⟨t,_,sub,a⟩ := k _ nw
  obtain ⟨_,x,y,p,q,z⟩ := (((pat _ nw).last ms iw) t).mp a
  rw [map_at m (sub _ p),map_at m (sub _ q)]
  exact z

end IU13B1.Neeman
