module
public import OrdinaryTropicalCounts16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Normal14 Ordinary16 Toric16.General16
variable {n d e:ℕ} {W:Set (Point n)} {B:Rows d n}
theorem matching_exists (m:Model W e) (pos:∀i j,0<B i j) (ih:Fin d)
    (h:Weighted15.RootChart (chart0 W) (plain B)) (C:ℝ) (cp:0<C)
    (proper:∀p∈W,‖logvec p.2‖≤C*(1+‖logvec (monMap B p.2)‖))
    (w:WeightCone d) (gen:w∈genericRates d):∃U,Matching h w U:=by
  let b:=fun k:ℕ=>1/((k:ℝ)+1)
  let v:=fun (k:ℕ)(i:Fin d)=>(Real.exp (w i/b k):ℂ)
  have bp (k):0<b k:=by dsimp [b];positivity
  have small:Tendsto b atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have tor (k):Torus (v k):=fun i=>by dsimp [v];exact_mod_cast (Real.exp_pos (w i/b k)).ne'
  have sample (k):b k • logvec (v k)=w:=by
    funext i
    simp only [v,Pi.smul_apply,smul_eq_mul,logvec,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.log_exp]
    field_simp [(bp k).ne']
  have base:Tendsto (fun k=>b k • logvec (v k)) atTop (𝓝 w):=by simp only [sample];exact tendsto_const_nhds
  obtain ⟨N,good⟩:=eventually_atTop.mp (log_evaluation v tor b bp small w gen base h.D h.nz).2
  let ι:=fun j:ℕ=>j+N
  have top:Tendsto ι atTop atTop:=tendsto_add_atTop_nat N
  obtain ⟨_,_,U,mU,_,_,_⟩:=full_cluster m pos ih h C cp proper (v∘ι) (fun j=>tor _) (fun j=>good (ι j) (Nat.le_add_left ..)) (b∘ι) (fun _=>bp _) (small.comp top) _ gen (base.comp top)
  exact ⟨U,mU⟩

/-- An actual positive integral multiplicity on every generic tropical fibre,
of constant total physical degree. Complete root banks on any complex base
sequence converging at the stated rate yield exactly these counts, and
every actual Laurent-tropical lift really occurs. -/
theorem positive_counts {W:Set (Point (d+2))} (m:Model W d) (hd:0<d):
    ∃(B:Rows d (d+2)) (h:Weighted15.RootChart (chart0 W) (plain B)),
      ∀w∈genericRates d,∃U:Fin h.m.natDegree→WeightCone (d+2),
      Matching h w U ∧ range U=Trop W∩(realRows B) ⁻¹' {w} ∧
      ∀V,Matching h w V→∀z,
       (Finset.univ.filter (fun i=>V i=z)).card=(Finset.univ.filter (fun i=>U i=z)).card:=by
  obtain ⟨B,pos,_,⟨h⟩,C,cp,proper⟩:=true_root_chart m
  refine ⟨B,h,fun w gen=>?_⟩
  obtain ⟨U,mU⟩:=matching_exists m pos ⟨0,hd⟩ h C cp proper w gen
  exact ⟨U,mU,universal_support m pos ⟨0,hd⟩ h C cp proper w gen U mU,fun V mV=>profile_uniqueness h w V U mV.1 mU.1⟩
end EAC.ResultI.StrictCone.Newton16
end
