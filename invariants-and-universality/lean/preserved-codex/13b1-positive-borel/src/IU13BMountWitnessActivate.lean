import IU13BMountWitnessBuild
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

theorem copy_test (bt : M.mem (M.succ α) (M.succ θ)) (da : M.mem δ α)
    (kw : M.mem k M.omega) (wt : M.mem w e.atoms.types)
    (gm : M.Map g M.omega (M.app Tower (M.succ α)))
    (packed : PacksFront M (M.app Tower (M.succ α)) δ
      (M.ordered (key a₀ (M.succ k)) w) (M.succ k) g query) :
    CopyTest M M.omega Tower a₀.sats e.lang e.payload δ w α g (M.succ k) (M.succ (M.succ k)) := by
  obtain ⟨η,A,s,f,le,de,am,fm,pm,front,order,truth⟩ := realized bt (below_top da) kw wt packed
  obtain ⟨_,tm⟩ := a₀.lev.1
  have et := below_top (below_le a₀.ord bt le)
  have nw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ kw)
  refine ⟨η,A,s,f,_,_,_,_,(M.mem_succ _ _).mp le,de,(tm.2 _ et).2,(a₀.satMap.2 _ et).2,
    (e.lm.2 _ wt).2,(e.pm.2 _ wt).2,am,fm,pm.1,?_,?_,?_,?_,truth⟩
  · intro i j x ih jh ix jx
    exact pm.2.1 i j ih jh ((map_at pm.1 ix).trans (map_at pm.1 jx).symm)
  · intro y yh
    obtain ⟨i,ih,ey⟩ := pm.2.2 _ yh
    exact ⟨i,ih,ey ▸ (pm.1.2 _ ih).2⟩
  · intro i x iq gx
    rw [←map_at gm gx,←front _ iq]
    exact (am.2 _ (below_top iq)).2
  intro i j x ih ij ax
  rw [←map_at am ax,←map_at pm.1 ij,←order _ ih]
  exact (fm.2 _ (M.omega_ord.1 _ nw _ ih)).2

theorem RecordAt.raise (rc : RecordAt a₀ k w β a)
    (same : ∀ i, M.mem i (M.succ k) → M.app g i = M.app a i) :
    RecordAt a₀ k w (M.succ β) g := by
  obtain ⟨η,α,τ,B,A,s,f,gap,eb,de,ad,ina,ta,word,am,pm,fr,ord,cert⟩ := rc
  exact ⟨η,α,τ,B,A,s,f,below_top gap,below_top eb,de,ad,ina,ta,word,am,pm,
    fun i iq => (fr i iq).trans (same i iq).symm,ord,cert⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
