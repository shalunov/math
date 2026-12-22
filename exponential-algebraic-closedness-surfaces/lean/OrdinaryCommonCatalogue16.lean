module
public import OrdinaryWallSamples16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
variable {n d:ℕ} {W:Set (Point n)}
abbrev Code (H:Finset (Cut d)):=↥H→Bool
def label (H:Finset (Cut d)) (v:WeightCone d):Code H:=fun j=>decide (0<j.val v)
def patch (H:Finset (Cut d))(σ:Code H):Set (WeightCone d):={v|regular H v ∧ label H v=σ}
def side (H:Finset (Cut d))(o u:WeightCone d):Code H:=
  fun j=>decide (0<j.val o ∨ (j.val o=0 ∧ 0<j.val u))

structure Catalogue (L:Layout W d) where
  walls:Finset (Cut d)
  reduced:0∉walls
  mass:Code walls→Branch d n→ℕ
  separates:∀v,regular walls v→Set.InjOn (fun f:Branch d n=>f v) L.jets
  counts:∀v,regular walls v→∀U,Matching L.h v U→∀j∈L.jets,mass (label walls v) j=hits U (j v)

theorem common_catalogue (L:Layout W d):Nonempty (Catalogue L):=by
  obtain ⟨H,hz,inj,agree⟩:=mass_arrangement L
  let live:=fun σ:Code H=>∃v,∃U, v∈patch H σ ∧ Matching L.h v U
  let mass:=fun (σ:Code H)(j:Branch d n)=>if e:live σ then hits (Classical.choose (Classical.choose_spec e)) (j (Classical.choose e)) else 0
  refine ⟨⟨H,hz,mass,inj,?_⟩⟩
  intro v reg U mU j jf
  let σ:=label H v
  have yes:live σ:=⟨v,U,⟨reg,rfl⟩,mU⟩
  let z:=Classical.choose yes
  let V:=Classical.choose (Classical.choose_spec yes)
  have data:z∈patch H σ ∧ Matching L.h z V:=Classical.choose_spec (Classical.choose_spec yes)
  have same:together H z v:=by
    intro a ha
    have eq:=congrFun data.1.2 ⟨a,ha⟩
    change decide (0<a z)=decide (0<a v) at eq
    simp only [decide_eq_decide] at eq;exact not_lt.symm.trans ((not_congr eq).trans not_lt)
  change mass σ j=_;simp only [mass,dif_pos yes]
  exact agree z v data.1.1 reg same V U data.2 mU j jf

theorem side_eventual (H:Finset (Cut d))(o u:WeightCone d)(tr:SimpleAlong H o u):
    ∀ᶠt:ℝ in 𝓝[>] 0,slide o u t∈patch H (side H o u):=by
  have each (j:↥H):∀ᶠt:ℝ in 𝓝[>] 0,j.val (slide o u t)≠0 ∧ label H (slide o u t) j=side H o u j:=by
    have val (t):j.val (slide o u t)=j.val o+t*j.val u:=by simp [slide]
    have ct:Continuous (fun t:ℝ=>j.val o+t*j.val u):=by fun_prop
    have lim:Tendsto (fun t:ℝ=>j.val o+t*j.val u) (𝓝[>] 0) (𝓝 (j.val o)):=by simpa using (ct.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    rcases lt_trichotomy (j.val o) 0 with l|z|h
    · filter_upwards [lim.eventually_lt_const l] with t lt;exact ⟨val t ▸ lt.ne,by simp [label,side,val,lt.not_gt,l.not_gt,l.ne]⟩
    · filter_upwards [self_mem_nhdsWithin] with t (tp:0<t)
      rcases lt_or_gt_of_ne (tr _ j.2 z) with l|h
      · have p:=mul_neg_of_pos_of_neg tp l
        exact ⟨by rw [val,z,zero_add];exact p.ne,by simp [side,label,val,z,l.not_gt,p.not_gt]⟩
      have p:=mul_pos tp h
      exact ⟨by rw [val,z,zero_add];exact p.ne',by simp [side,label,val,z,h,p]⟩
    filter_upwards [lim.eventually_const_lt h] with t gt;exact ⟨val t ▸ gt.ne',by simp [label,side,val,h,gt]⟩
  filter_upwards [eventually_all.mpr each] with t all
  exact ⟨fun f hf=>(all ⟨f,hf⟩).1,funext fun j=>(all j).2⟩

theorem Catalogue.side_stable {L:Layout W d}(C:Catalogue L)(o u:WeightCone d)(tr:SimpleAlong C.walls o u):
    Stable L o u (C.mass (side C.walls o u)):=by
  filter_upwards [side_eventual C.walls o u tr] with t ⟨reg,code⟩
  exact ⟨C.separates _ reg,fun U hU f hf=>code ▸ C.counts _ reg U hU f hf⟩
end EAC.ResultI.StrictCone.Newton16
end
