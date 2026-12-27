import PowerCodes1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

/-- The list is an internal image of a set of small metric presentations.
    Its entries contain the literal group laws and full product topology. -/
theorem abelian_lists (cp : M.CountablePower M.K)
    (h : GroupUpper M (MetricClass M Abelian)) : GroupUpper M (AllAbelian M) := by
  obtain ⟨Z,size,j,r⟩ := h
  obtain ⟨Y,b,l⟩ := count_image Z (M.env M.K) (fun s => PowerCode M (s 2) (s 1) (s 0))
    (by apply dPowerCode) (by apply dPowerCode) (by
      intro z hz
      obtain ⟨H,t,rfl,m⟩ := j _ hz
      obtain ⟨P,_,_,_,g,_⟩ := grid_at H cp m
      exact ⟨_,(grid_code H P g).mpr rfl,fun _ k => (grid_code H P g).mp k⟩)
  refine ⟨Y,ZFCModel.trans b size,?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,p⟩ := (l _).mp hy
    obtain ⟨H,t,rfl,m⟩ := j _ hz
    obtain ⟨P,T,_,_,g,a⟩ := grid_at H cp m
    exact ⟨P,T,(grid_code H P g).mp p,a⟩
  rintro G s ⟨hs,ab,w⟩
  obtain ⟨R,d⟩ := w
  obtain ⟨J,u,q,localMaps⟩ := common_factor G (hs.sin G ab) ab ⟨R,d⟩ cp R
  obtain ⟨H,t,f,hz,inc⟩ := r J u q
  obtain ⟨L,v,e,m⟩ := j _ hz
  obtain ⟨rfl,rfl⟩ := same_diagram H e
  obtain ⟨P,T,_,_,g,_⟩ := grid_at H cp m
  obtain ⟨k,a⟩ := from_good G H P g hs ab R d (by
    intro i hi
    obtain ⟨_,x⟩ := localMaps _ hi
    exact good_after G J H hs.toGroupTopology x inc)
  exact ⟨P,T,k,(l _).mpr ⟨_,hz,(grid_code H P g).mpr rfl⟩,a⟩

def AllUpperBounds (M : ZFCModel.{0}) :=
  MetricLists M ∧ GroupUpper M (AllAbelian M) ∧ BanachLists M

theorem extension_upper_bounds (cont : M.Equinum (M.power M.omega) M.K) :
    AllUpperBounds M := by
  have cp := continuum_power M cont
  have j := metric_lists cp
  exact ⟨j,abelian_lists cp j.2.1,banach_lists cont⟩

end IU1796.History
