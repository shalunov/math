import ScaleRule

/-! Existence of a common row from Hyp alone, with any prescribed lower bound below the target. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
universe u
namespace ClosedSites.Shared
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Model
open scoped Classical
variable {M D L V S T E J a b i j k r x y z f g X Y n t I U F R : ZFSet.{u}} {δ : Ordinal.{u}}
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open Ordinal Order
local notation "Ω" => ord ω
variable {α β : Ordinal.{u}}


theorem earlier_jump (ub : Unbounded M L) (o : OrdinalSet L)
    {u v : ZFSet.{u}} (rl : r ∈ L) (ur : u ∈ r) (vr : v ∈ r)
    (iu : Initial M u) (uv : Next M u v) (tu : t ∈ u) :
    ∃ s ∈ r, ∃ e ∈ r, Next M t s ∧ Next M s e ∧ (e = v ∨ e ∈ v) := by
  have ul := o.1 _ rl _ ur
  have vl := o.1 _ rl _ vr
  obtain ⟨s,⟨sl,ts⟩,_⟩ := ub.successor o (o.1 _ ul _ tu)
  have sv : s ∈ v := by
    rcases o.2.2 _ sl _ ul with lt|eq|gt
    · exact o.2.1 _ vl _ uv.1 _ lt
    · exact eq.symm ▸ uv.1
    exact (ts.2.2 u gt ⟨tu,iu⟩).elim
  obtain ⟨e,⟨el,se⟩,_⟩ := ub.successor o sl
  have le : e = v ∨ e ∈ v := by
    rcases o.2.2 _ el _ vl with lt|eq|gt
    · exact .inr lt
    · exact .inl eq
    exact (se.2.2 v gt ⟨sv,uv.2.1⟩).elim
  exact ⟨s,o.2.1 _ rl _ vr _ sv,e,le.elim (fun k => k.symm ▸ vr)
    (fun k => o.2.1 _ rl _ vr _ k),ts,se,le⟩

theorem choose_wide_scale (W : Space M) (H : Hyp M D L) (bl : b ∈ L) :
    ∃ V ∈ M, Scale M D L V ∧ Wide b L V := by
  have o := H.singular.1.1.1
  have ub := initials_unbounded W H
  obtain ⟨g,gm,guide,cof⟩ := H.cf.2.1
  have code := pick_defined W H.index H.bound (W.down H.bound bl) gm
  obtain ⟨V,vm,fn,row⟩ := recursive W H.index H.cf.1 (initial_index W H.bound H.singular.1)
    code (fun _ hi _ fm go => pick_site W H bl guide hi fm go.1)
  refine ⟨V,vm,⟨⟨fn,?_,?_⟩,?_⟩,?_⟩
  · intro i hi r rl ir
    obtain ⟨reg,u,ur,_,_,_,_,du,_⟩ := row i hi r ir
    exact ⟨o.2.1 _ rl _ ur _ du,reg⟩
  · intro y yl
    obtain ⟨i,hi,t,_,it,yt⟩ := cof y yl
    obtain ⟨r,ir,_⟩ := fn.2 i hi
    have rl := (pair_mem_prod.mp (fn.1 ir)).2
    obtain ⟨_,u,ur,_,_,_,_,_,_,_,_,_,_,x,_,ix,xu⟩ := row _ hi _ ir
    have tu : t ∈ u := (guide.2 i hi).unique ix it ▸ xu
    have yu : y ∈ u := yt.elim (fun k => k.symm ▸ tu)
      (fun k => o.2.1 _ (o.1 _ rl _ ur) _ tu _ k)
    exact ⟨i,hi,r,rl,ir,o.2.1 _ rl _ ur _ yu⟩
  · intro i hi r rl ir
    obtain ⟨_,u,ur,v,vr,w,wr,_,_,iu,uv,vw,ab,_⟩ := row _ hi _ ir
    have gaps (j) (ji : j ∈ i) (t) (tl : t ∈ L) (jt : pair j t ∈ V) :=
      earlier_jump ub o rl ur vr iu uv (ab _ ji _ tl (part_pair.mpr ⟨jt,ji,tl⟩))
    refine ⟨?_,fun _ => ⟨v,vr,w,wr,uv.2.1,vw,gaps⟩⟩
    intro j ji t tl jt
    obtain ⟨s,sr,e,er,ts,se,_⟩ := gaps _ ji _ tl jt
    exact ⟨s,sr,e,er,ts,se⟩
  have zi := index_infinite W H (order_code.mpr Ordinal.omega0_pos)
  obtain ⟨r,ir,_⟩ := fn.2 _ zi
  have rl := (pair_mem_prod.mp (fn.1 ir)).2
  obtain ⟨_,u,ur,_,_,_,_,_,bu,_⟩ := row _ zi _ ir
  exact ⟨r,rl,ir,o.2.1 _ rl _ ur _ bu⟩

theorem choose_sites (W : Space M) (H : Hyp M D L) (nf : ¬ Fixed M L) :
    ∃ a b V, IndexData M L a b ∧ V ∈ M ∧ Scale M D L V ∧ Wide b L V := by
  obtain ⟨a,b,index⟩ := index_data W H.bound H.singular.1.1.1 nf
  obtain ⟨V,vm,row,large⟩ := choose_wide_scale W H index.2.1
  exact ⟨a,b,V,index,vm,row,large⟩

end ClosedSites.Shared
end
