module
public import StrictValuedFaces16
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP StrictCone StrictCone.Freeze15 Return14
variable {n m N q d k:ℕ} {B:Set (Vec k)}
theorem complete_of_projective (V:HExp q (n+1) m) (c:Vec m) (X:Set (Vec n))
    (hit:∀H,HEval V c H=0 ↔∃z∈projectiveLocus X,‖z‖=1∧Through H z):incidenceComplete V c:=by
  intro H
  constructor
  · intro h;obtain ⟨z,mem,n,thr⟩:=(hit H).mp h
    exact ⟨z,(fun L th=>(hit L).mpr ⟨z,mem,n,th⟩),n,thr⟩
  · rintro ⟨z,hz,_,th⟩;exact hz H th
theorem complete_ratio (V:HExp q N m) (c:Vec m) (j:Fin m) (nj:c j≠0):
    incidenceComplete V (ratio c j) ↔incidenceComplete V c:=by
  have eq:ratio c j=(c j)⁻¹ • c:=by ext;simp [ratio,div_eq_inv_mul]
  rw [eq]
  refine ⟨fun h=>?_,fun h=>heval_smul_complete _ h _ (inv_ne_zero nj)⟩
  simpa [smul_smul,nj] using heval_smul_complete V h (c j) nj

theorem FrozenBank.incidence {τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ} {L:ℝ→Vec (n+1)} {p x}
    (C:FrozenBank B n τ x p L) (inj:Function.Injective C.data.w) (Y:Set (Vec (k+n)))
    (valid:∀ω:CoordRing B→ₐ[ℂ]ℂ,ω C.h≠0→C.data.valid Y ω) (lim:Tendsto p atTop (𝓝 x))
    (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹): C.s C.pivot=1 ∧incidenceComplete C.data.w C.s:=by
  classical
  let U (t:ℝ):=scaledRecord C.data.w (C.data.coeffs (τ (p t))) (expV (L t))
  let W (t:ℝ):=ratio (U t) C.pivot
  have co:Tendsto W atTop (𝓝 C.s):=C.limit
  have yes:∀ᶠ t in atTop,U t C.pivot≠0 ∧incidenceComplete C.data.w (W t):=by
    filter_upwards [lim.eventually C.O1.1,time,eventually_gt_atTop (0:ℝ)] with t prop tz pos
    have pn:p t 0≠0:=tz.trans_ne (inv_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne'))
    obtain ⟨hn,ok⟩:=prop pn
    have vor:=valid (τ (p t)) hn
    have nz:U t C.pivot≠0:=exp_scaled_nz _ _ _ _ ((ok C.pivot).2.mpr C.live)
    exact ⟨nz,(complete_ratio _ _ _ nz).mpr (scaled_complete _ _ (complete_of_projective _ _ _ vor.2.2.2.2.2) _ (fun _=>Complex.exp_ne_zero _))⟩
  have pivot:C.s C.pivot=1:=tendsto_nhds_unique ((tendsto_pi_nhds.mp co) C.pivot) (tendsto_const_nhds.congr' (yes.mono fun t h=>(div_self h.1).symm))
  have live:C.s≠0:=fun zero=>(zero_ne_one (α:=ℂ)) ((congrFun zero C.pivot).symm.trans pivot)
  have nt:Tendsto (fun j:ℕ=>(j:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  obtain ⟨N,good⟩:=eventually_atTop.mp (nt.eventually yes)
  let T (j:ℕ):ℝ:=(j+N:ℕ)
  have ttop:Tendsto T atTop atTop:=nt.comp (tendsto_atTop_mono (fun j=>Nat.le_add_right j N) tendsto_id)
  refine ⟨pivot,limit_incidence _ (fun j=>W (T j)) _ (fun j=>HSupport C.data.w (W (T j))) (co.comp ttop) (fun _=>Subset.rfl) ?_ (distinct_live inj live)⟩
  intro j H;exact ((good (j+N) (Nat.le_add_left N j)).2 H).mp
end EAC.ResultI.Phase15
end
