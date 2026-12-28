import IU11121RowsRetract
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem kernel_sampler (l : Leb V.toSets i b μ) (prod : Product V.toSets i b i b p d)
    (std : Standard V.toSets i b y c) (ker : Kernel V.toSets i b y c Q) :
    ∃ t, Sampler V.toSets i b μ y c Q p d t := by
  obtain ⟨f,k,mf,mk,left⟩ := standard_retract l.1 std
  obtain ⟨r,tab⟩ := ray_table l.1 mf
  obtain ⟨g,mg,ev⟩ := joint_quantile l prod ker tab
  obtain ⟨t,mt,read⟩ := measurable_follow mg mk
  refine ⟨t,prod,mt,?_⟩
  intro x e mx me
  obtain ⟨a,ma,pa⟩ := mk.2 _ me
  have pre : Pre V.toSets y f a e := by
    intro v
    by_cases mv : V.mem v y
    · rw [pa,left _ mv,and_iff_right mv,and_iff_right (mf.1.2 _ mv).1]
    exact iff_of_false (fun m => mv ((V.laws.power_spec _ _).mp (std.2.1.1 _ me) _ m))
      (fun h => mv h.1)
  obtain ⟨s,ms,h,hs⟩ := quantile_slice l prod ker mf tab mg.1 ev mx ma me pre
  refine ⟨_,ms,h,fun z => (hs z).trans (and_congr_right fun mz => ?_)⟩
  have m := (prod_mem prod.1).mpr ⟨mx,mz⟩
  rw [pa,and_iff_right (mg.1.2 _ m).1,read _ m]

theorem sampler_trace (l : Leb V.toSets i b μ) (prod : Product V.toSets i b i b p d)
    (std : Standard V.toSets i b y c) (out : Product V.toSets i b y c U E)
    (ker : Kernel V.toSets i b y c Q) (ms : V.Map s i i) :
    ∃ t f, Sampler V.toSets i b μ y c Q p d t ∧ Read V.toSets i y s t f ∧
      ∀ ν, SeedTests V i b μ d ν s → Realizes V.toSets i b y U E ν Q f := by
  obtain ⟨t,sam⟩ := kernel_sampler l prod std ker
  obtain ⟨f,rf,h⟩ := sampler_realization l.2.1.1 std.2.1 out sam ms
  exact ⟨_,_,sam,rf,fun _ test => (h _ test).2⟩

end
end IU11121.Spectra.FreshRows
