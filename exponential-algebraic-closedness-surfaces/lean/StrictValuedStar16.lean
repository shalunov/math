module
public import StrictReverseFace16
public import StrictValuedPolyhedra16
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14
variable {n m q:ℕ}
theorem score_winners_near (V:HExp q (n+1) m) (c:Vec m) (a:Fin m→ℝ) (w:Space n):
    ∀ᶠ y in 𝓝 w,∀i,low c (fun j=>a j+costDir V y j) i→low c (fun j=>a j+costDir V w j) i:=by
  let f(i:Fin m)(y:Space n):ℝ:=a i+costDir V y i
  have ct(i):Continuous (f i):=by
    change Continuous (fun y=>a i+qaxis _ y);simp_rw [←qrow_apply];exact continuous_const.add (qrow _).continuous
  have keep(i j:Fin m):∀ᶠ y in 𝓝 w,f i w<f j w→f i y<f j y:=by
    by_cases h:f i w<f j w
    · exact ((ct i).continuousAt.tendsto.eventually_lt (ct j).continuousAt.tendsto h).mono (fun _ l _=>l)
    · exact .of_forall (fun _ l=>False.elim (h l))
  filter_upwards [eventually_all.mpr (fun i=>eventually_all.mpr (keep i))] with y hy i hit
  refine ⟨hit.1,fun j hj=>?_⟩;by_contra! bad
  exact (hy j i bad).not_ge (hit.2 j hj)

/-- Exact equality of the germ of the nontrivially valued coefficient
support and the ALL-Laurent ordinary fan of the genuine initial support.
One neighbourhood works for every direction, including all walls. -/
theorem valued_local_star (V:HExp q (n+1) m) (inj:Function.Injective V) (c:Vec m) (nz:c≠0) (a:Fin m→ℝ) (w:Space n)
    (good:let h:=inCoeff c (fun j=>a j+costDir V w j); h≠0∧incidenceComplete V h):
    ∀ᶠ y in 𝓝 w,y∈valuedSupport V c a ↔ y-w∈Trop (toricSupport V (inCoeff c (fun j=>a j+costDir V w j))):=by
  let h:=inCoeff c (fun i=>a i+costDir V w i)
  filter_upwards [score_winners_near V c a w] with y hy
  have idn:inCoeff h (costDir V (y-w))=inCoeff c (fun i=>a i+costDir V y i):=by
    rw [score_difference V a];exact chord_initial c nz _ _ hy
  change (toricSupport V _).Nonempty ↔ _
  rw [←idn]
  exact ⟨face_tropical V inj good.1 good.2 _,tropical_face V good.1⟩

theorem FrozenBank.valued_local_star {k d:ℕ} {B:Set (Vec k)} {τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ} {L:ℝ→Vec (n+1)} {p x}
    (C:FrozenBank B n τ x p L) (inj:Function.Injective C.data.w) (Y:Set (Vec (k+n)))
    (valid:∀ω:CoordRing B→ₐ[ℂ]ℂ,ω C.h≠0→C.data.valid Y ω) (lim:Tendsto p atTop (𝓝 x))
    (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹) (w:Space n):
    let h:=inCoeff C.residue (fun j=>(C.order j:ℝ)+costDir C.data.w w j)
    ∀ᶠ y in 𝓝 w,y∈valuedSupport C.data.w C.residue (fun i=>(C.order i:ℝ)) ↔
      y-w∈Trop (toricSupport C.data.w h):=by
  have gd:=C.all_initials inj Y valid lim time w
  have nz:C.residue≠0:=by
    intro no;apply gd.1;funext i;simp [inCoeff,low,no]
  exact Phase15.valued_local_star _ inj _ nz _ w gd
end EAC.ResultI.Phase15
end
