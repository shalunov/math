module
public import WeightedClockReadout16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Clock
open Wronskian16
variable {K:Type}[Field K][Algebra ℂ K]
def germRing : (ℂ→K)→+*ClockGerm K where
  toFun:=Germ.ofFun
  map_zero':=rfl
  map_one':=rfl
  map_add' _ _:=rfl
  map_mul' _ _:=rfl

theorem clock_det {N:ℕ}(A:Matrix (Fin N) (Fin N) (T K)):
    repClock A.det=ᶠ[nearClock] fun t=>Matrix.det (fun i j=>repClock (A i j) t):=by
  let F:Matrix (Fin N) (Fin N) (ℂ→K):=fun i j=>repClock (A i j)
  have pt:F.det=fun t=>Matrix.det (fun i j=>repClock (A i j) t):=by
    funext t;exact (Pi.evalRingHom (fun _:ℂ=>K) t).map_det F
  have eq:(formalAtClock (K:=K)).mapMatrix A=germRing.mapMatrix F:=by
    ext i j;exact (rep_ok (A i j)).symm
  rw [←pt];apply Germ.coe_eq.mp
  exact (rep_ok _).trans (((formalAtClock (K:=K)).map_det A).trans ((congrArg Matrix.det eq).trans (germRing.map_det F).symm))

theorem clock_jet (δ:Derivation ℂ K K)(Δ:Derivation ℂ (T K) (T K))
    (rd:∀p:K[X],Δ (inc p)=inc (pder δ p))(r γ:T K)(m:ℕ):
    repClock (jet Δ r γ m)=ᶠ[nearClock] fun t=>jet δ (repClock r t) (repClock γ t) m:=by
  induction m with
  | zero=>rfl
  | succ m ih=>
    let w:=jet Δ r γ m
    filter_upwards [clock_add (Δ w) (r*w),clock_deriv δ Δ rd w,clock_mul r w,ih] with t hh hd hm hi
    change repClock (Δ w+r*w) t=_;rw [hh,hd,hm];dsimp only [w];rw [hi];rfl

/-- Simultaneous honest specialization of the factored derivative minor: no field
hom ℂ(t)→ℂ and no per-clock uniformizer or independent-jet assumption. -/
theorem physical_jet_minor {N:ℕ}(δ:Derivation ℂ K K)(Δ:Derivation ℂ (T K) (T K))
    (rd:∀p:K[X],Δ (inc p)=inc (pder δ p))(r γ:Fin N→T K)
    (nz:Matrix.det (fun i (j:Fin N)=>jet Δ (r i) (γ i) j.val)≠0):
    ∀ᶠt in 𝓝[≠] (0:ℂ),Matrix.det (fun i (j:Fin N)=>jet δ (repClock (r i) t) (repClock (γ i) t) j.val)≠0:=by
  let A:Matrix (Fin N) (Fin N) (T K):=fun i j=>jet Δ (r i) (γ i) j.val
  have eq:∀ᶠt in nearClock,∀i (j:Fin N),repClock (A i j) t=jet δ (repClock (r i) t) (repClock (γ i) t) j.val:=
    Filter.eventually_all.mpr fun i=>Filter.eventually_all.mpr fun j=>clock_jet δ Δ rd _ _ _
  filter_upwards [clock_ne nz,clock_det A,eq] with t hn hd hj
  change repClock A.det t≠0 at hn;rw [hd] at hn;simpa only [hj] using hn
end EAC.ResultI.Weighted15.Leaf16.Clock
end
