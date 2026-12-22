module
public import WeightedNormalizedLift16
public import Mathlib.GroupTheory.Perm.Cycle.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
variable {b:ℂ}{h:ℝ}{S:punctDisc b (Real.exp h)→Finset ℂ}
abbrev Orbit (S:punctDisc b (Real.exp h)→Finset ℂ):=Quotient (Equiv.Perm.SameCycle.setoid (rootTurn b h S))
def orbitOf (g:clockLifts b h S):Orbit S:=Quotient.mk _ g
def rep (i:Orbit S):clockLifts b h S:=i.out
theorem orbit_rep (i:Orbit S):orbitOf (rep i)=i:=Quotient.out_eq i
def diskPoint (g:clockLifts b h S)(x:half h):ℂ:=Complex.exp (x.val/(ramification g:ℂ))
theorem disk_point (cover:IsCoveringMap (graphProj S))(g:clockLifts b h S){f:ℂ→ℂ}(m:ModelsLift g f)(x:half h):
    diskPoint g x∈rootDisc h (ramification g) \ {0} ∧
    (diskPoint g x)^(ramification g)=Complex.exp x.val ∧ f (diskPoint g x)=readLift g x:=by
  let a:=ramification g
  have ap:0<a:=positive_ramification cover g
  have nr:(a:ℂ)≠0:=by exact_mod_cast ap.ne'
  have rr:(0:ℝ)<a:=by exact_mod_cast ap
  have e: (a:ℂ)*(x.val/(a:ℂ))=x.val:=by field_simp
  have small:diskPoint g x∈rootDisc h (ramification g):=by
    change dist (Complex.exp (x.val/(a:ℂ))) 0<Real.exp (h/(a:ℝ))
    rw [dist_zero_right,Complex.norm_exp,Real.exp_lt_exp]
    rw [show (a:ℂ)=((a:ℝ):ℂ) by norm_cast,Complex.div_ofReal_re]
    exact (div_lt_div_iff_of_pos_right rr).mpr x.2
  have nz:diskPoint g x≠0:=Complex.exp_ne_zero _
  refine ⟨⟨small,nz⟩,?_,?_⟩
  · change (Complex.exp (x.val/(a:ℂ)))^a=Complex.exp x.val;rw [←Complex.exp_nat_mul,e]
  · have eq:=m _ small nz (x.val/(a:ℂ)) rfl
    change f _=extended (readLift g) ((a:ℂ)*(x.val/(a:ℂ))) at eq
    rw [e,extended,dif_pos x.2] at eq;exact eq
def parametrization (f:ℂ→ℂ)(b:ℂ)(m:ℕ)(z:ℂ):ℂ × ℂ:=(b+z^m,f z)
/-- Coincidence of genuine non-central points implies equality of monodromy
orbits, not just equality of the raw defining equation's components. -/
theorem orbit_of_overlap (cover:IsCoveringMap (graphProj S)){g k:clockLifts b h S}
    {f j:ℂ→ℂ}(mf:ModelsLift g f)(mj:ModelsLift k j){z w:ℂ}
    (hz:z∈rootDisc h (ramification g) \ {0})(hw:w∈rootDisc h (ramification k) \ {0})
    (eq:parametrization f b (ramification g) z=parametrization j b (ramification k) w):
    orbitOf g=orbitOf k:=by
  have zz:z≠0:=hz.2;have ww:w≠0:=hw.2
  let x:half h:=⟨(ramification g:ℂ)*log z,log_mem_half (positive_ramification cover g) hz.1 zz⟩
  let y:half h:=⟨(ramification k:ℂ)*log w,log_mem_half (positive_ramification cover k) hw.1 ww⟩
  have e:Complex.exp x.val=Complex.exp y.val:=by
    have q:z^ramification g=w^ramification k:=add_left_cancel (congrArg Prod.fst eq)
    simpa only [x,y,exp_nat_mul,exp_log zz,exp_log ww] using q
  obtain ⟨n,s⟩:=Complex.exp_eq_exp_iff_exists_int.mp e
  have xy:x=shiftInt h n y:=Subtype.ext s
  have v:f z=j w:=congrArg Prod.snd eq
  rw [mf z hz.1 zz _ (exp_log zz),mj w hw.1 ww _ (exp_log ww)] at v
  change extended (readLift g) x.val=extended (readLift k) y.val at v
  simp only [extended,dif_pos x.2,dif_pos y.2] at v
  rw [xy,←read_int] at v
  have pk:((rootTurn b h S)^n) g=k:=(readEquiv cover y).injective (Subtype.ext v)
  exact Quotient.sound (show (rootTurn b h S).SameCycle g k from ⟨n,pk⟩)
theorem orbit_cover (cover:IsCoveringMap (graphProj S))(f:Orbit S→ℂ→ℂ)
    (model:∀i,ModelsLift (rep i) (f i))(w:punctDisc b (Real.exp h))(z:ℂ)(mem:z∈S w):
    ∃i:Orbit S,∃t∈(rootDisc h (ramification (rep i)) \ {0}),
      parametrization (f i) b (ramification (rep i)) t=(w.val,z):=by
  have dif:w.val-b≠0:=sub_ne_zero.mpr w.2.2
  let x:half h:=⟨log (w.val-b),by
    change (log (w.val-b)).re<h;rw [Complex.log_re,←Real.exp_lt_exp,Real.exp_log (norm_pos_iff.mpr dif)];simpa only [Metric.mem_ball,dist_eq_norm] using w.2.1⟩
  have ex:Complex.exp x.val=w.val-b:=exp_log dif
  have atw:clockMap b h x=w:=by apply Subtype.ext;change b+Complex.exp x.val=w.val;rw [ex];abel
  have hz:z∈S (clockMap b h x):=atw ▸ mem
  let g:clockLifts b h S:=(readEquiv cover x).symm ⟨z,hz⟩
  have read:readLift g x=z:=congrArg Subtype.val ((readEquiv cover x).apply_symm_apply ⟨z,hz⟩)
  let i:=orbitOf g
  have cycle:(rootTurn b h S).SameCycle (rep i) g:=Quotient.exact (orbit_rep i)
  obtain ⟨n,pull⟩:=cycle
  let y:=shiftInt h n x
  obtain ⟨dt,en,v⟩:=disk_point cover (rep i) (model i) y
  refine ⟨i,diskPoint (rep i) y,dt,Prod.ext ?_ ?_⟩
  · change b+(diskPoint (rep i) y)^_=w.val
    rw [en];change b+Complex.exp (x.val+(n:ℂ)*turn)=w.val
    rw [show Complex.exp (x.val+(n:ℂ)*turn)=Complex.exp x.val from Complex.exp_periodic.int_mul n _,ex];abel
  · change f i _=z;rw [v];change readLift (rep i) (shiftInt h n x)=z
    rw [←read_int,pull,read]
end EAC.ResultI.Weighted15.Divisor16
end
