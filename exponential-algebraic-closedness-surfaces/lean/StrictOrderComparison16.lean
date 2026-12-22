module
public import StrictActualKummer16
public import StrictResidueDetection15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix
open scoped Classical
namespace EAC.ResultI.Toric16.Kummer
open Normal14 StrictCone Newton
variable {d n:ℕ}

theorem corner_limit (C:Rows n d) (f:Vec d→Vec n) (u:Fin n→Vec d→ℂ)
    (a:∀i,AnalyticAt ℂ (u i) 0) (nz:∀i,u i 0≠0)
    (e:∀ᶠ t in 𝓝 (0:Vec d),Torus t→∀i,f t i=u i t*monMap C t i):
    Tendsto (actualLogJac f) (𝓝[{t|Torus t}] 0) (𝓝 (castOrders C)):=by
  have l: Tendsto (cornerJac C u) (𝓝[{t|Torus t}] 0) (𝓝 (castOrders C)):=by
    rw [show castOrders C=cornerJac C u 0 by ext i j; simp [castOrders,cornerJac]]
    exact (cornerJac_continuousAt C u a nz).tendsto.mono_left nhdsWithin_le_nhds
  apply l.congr'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (actualLogJac_near_corner C f u a nz e),self_mem_nhdsWithin] with t h ht
  exact (h ht).symm

/-- The signed orders in a multivariate toric germ are uniquely determined
by its actual logarithmic Jacobian; no generic choice of coordinate axes. -/
theorem orders_unique (C E:Rows n d) (f:Vec d→Vec n) (u v:Fin n→Vec d→ℂ)
    (a:∀i,AnalyticAt ℂ (u i) 0) (nz:∀i,u i 0≠0)
    (eq:∀ᶠ t in 𝓝 (0:Vec d),Torus t→∀i,f t i=u i t*monMap C t i)
    (a':∀i,AnalyticAt ℂ (v i) 0) (nz':∀i,v i 0≠0)
    (eq':∀ᶠ t in 𝓝 (0:Vec d),Torus t→∀i,f t i=v i t*monMap E t i):C=E:=by
  haveI:=torus_nhdsWithin_neBot d
  have e:=tendsto_nhds_unique (corner_limit C f u a nz eq) (corner_limit E f v a' nz' eq')
  ext i j;have s:=congrFun (congrFun e i) j;change (C i j:ℂ)=(E i j:ℂ) at s;exact_mod_cast s

def axis (i:Fin d):Fin d→ℕ:=fun j=>if i=j then 1 else 0
theorem mon_axis (i:Fin d) (t:Vec d):monom (axis i) t=t i:=by simp [monom,axis,apply_ite]

def powerOrders (D:Data d):Rows d d:=fun i j=>(D.2.2.2 * exponent D.1 D.2.1 (axis i) j:ℕ)
def baseUnit (D:Data d) (i:Fin d):ℂ:=monom (exponent D.1 D.2.1 (axis i)) (fun _=>D.2.2.1)

theorem input_orders (D:Data d) (t:Vec d) (i:Fin d):
    input D t i=baseUnit D i * monMap (powerOrders D) t i:=by
  rw [←mon_axis i (input D t)]
  change monom _ (change _ _ (_ • powers _ t))=_
  rw [monom_change,scalar_prefix,powers_monom]
  apply congrArg (fun x=>baseUnit D i*x)
  change (∏j,t j^(D.2.2.2*exponent D.1 D.2.1 (axis i) j))= ∏j,t j^((D.2.2.2*exponent D.1 D.2.1 (axis i) j:ℕ):ℤ)
  simp only [zpow_natCast]
theorem baseUnit_ne (D:Data d) (rp:0<D.2.2.1) (i:Fin d):baseUnit D i≠0:=by
  unfold baseUnit monom
  exact Finset.prod_ne_zero_iff.mpr (fun j _=>pow_ne_zero _ (Complex.ofReal_ne_zero.mpr rp.ne'))

theorem powerOrders_entry (D:Data d) (i j:Fin d):powerOrders D i j =
    (D.2.2.2:ℤ)* ((if i=j then 1 else 0)+(D.2.1:ℤ)*D.1 i):=by
  simp [powerOrders,Newton.exponent,Newton.weight,axis,mul_ite, apply_ite]

end EAC.ResultI.Toric16.Kummer
end
