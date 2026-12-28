import IU11121RowsThinHull
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem pure_of_null_rest (pr : Probability V.toSets y c ν) (ms : V.mem s c)
    (zero : V.app ν s = V.empty) (bound : V.AtMost (omitE V y s) V.omega) :
    Pure V.toSets y ν := by
  have al := sigma_field pr.1
  have ch := probability_charge pr
  have mt := inO al al.2.1 ms
  have eq := charge_part al ch al.2.1 ms (field_sub al ms)
  rw [(qty_zero ch.1 ms).mpr zero,zero_add] at eq
  refine ⟨_,field_sub al mt,bound,?_⟩
  rw [← qty_val ch.1 mt,eq,qty_val ch.1 al.2.1]
  exact pr.2.2.2.2.1

/-- A realizing map in a universe with density of extremes on interval
graphs forces pure atomicity for every standard Borel target. -/
theorem realization_forces_pure (law : Law V i b μ p d ρ)
    (dense : ∀ F, V.Map F i i → DenseExtreme V.toSets d (Graph V.toSets i b i p d μ F))
    (std : Standard V.toSets i b y c) (out : Product V.toSets i b y c w e)
    (ker : Kernel V.toSets i b y c Q) (real : Realizes V.toSets i b y w e μ Q f) :
    AE V.toSets i b μ (fun x => Pure V.toSets y (V.app Q x)) := by
  obtain ⟨ν,joint⟩ := kernel_joint law std out ker
  obtain ⟨F,η,u,h,mF,go,mu,inj,mh,rh,pushη⟩ := retract_laws law std out real joint
  obtain ⟨a,ma,small,zero⟩ := governing_hull law.1.1 law.2.1 go (dense F mF)
  have al := sigma_field law.2.1.2.1
  have mt := inO al al.2.1 ma
  obtain ⟨s,ms,pre⟩ := mh.2 _ mt
  have zs := (pushη _ _ mt ms pre).symm.trans zero
  obtain ⟨r,mr,zr,ae⟩ := (joint.2.2 _ ms).mp zs
  obtain ⟨g,mg,sec⟩ := sections std.2.1 out ms
  refine ⟨_,mr,zr,?_⟩
  intro x mx off
  obtain ⟨t,st,zt⟩ := ae x mx off
  rw [section_eq st (sec x mx)] at zt
  obtain ⟨l,_,ml,inc⟩ := small x mx
  refine pure_of_null_rest (ker.2.1 _ mx) (mg.2 _ mx).1 zt
    (ZFCModel.trans (image_bound mu inj (fun _ m => ((onO _ _ _ _).mp m).1) ?_) ml)
  intro z mz
  obtain ⟨zy,no⟩ := (onO _ _ _ _).mp mz
  have zi := (mu.2 _ zy).1
  apply inc _ zi
  by_contra miss
  apply no
  rw [sec x mx,pre,rh _ _ mx zy,onO]
  exact ⟨zy,(prod_mem out.1).mpr ⟨mx,zy⟩,(prod_mem law.2.1.1).mpr ⟨mx,zi⟩,miss⟩

end
end IU11121.Spectra.FreshRows
