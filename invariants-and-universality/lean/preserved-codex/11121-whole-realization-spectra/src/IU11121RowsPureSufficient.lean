import IU11121RowsAtomSelection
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


/-- No agreement, density, or assumption about the cardinal of the continuum
is needed for the positive direction of the first spectrum. -/
theorem pure_realized (law : Law V i b μ p d ρ) (std : Standard V.toSets i b y c)
    (out : Product V.toSets i b y c w e) (ker : Kernel V.toSets i b y c Q)
    (pure' : AE V.toSets i b μ (fun x => Pure V.toSets y (V.app Q x))) :
    ∃ f, Realizes V.toSets i b y w e μ Q f := by
  obtain ⟨ν,joint⟩ := kernel_joint law std out ker
  obtain ⟨A,h,read,mh,inj,assigned⟩ := pure_points law std out ker joint pure'
  obtain ⟨r,mr,zr,off⟩ := pure'
  obtain ⟨f,mf,hit,atom⟩ := assigned_atoms law.1.1 std ker mh inj assigned off
  refine ⟨_,internal_two_tests V.laws std.2.1 out mf ⟨?_,?_⟩⟩
  · exact fun a ma hi => hit _ ((read _).mpr ⟨ma,fun z => hi ((joint.2.2 _ ma).mp z)⟩)
  · exact fun _ ma ae => selected_off_null law.1.1 std law.1.2.1 out ker mf mr zr atom ma ae

theorem pure_spectrum_of_density (law : Law V i b μ p d ρ)
    (dense : ∀ F, V.Map F i i → DenseExtreme V.toSets d (Graph V.toSets i b i p d μ F)) :
    Spectrum V.toSets i b μ (Pure V.toSets) := by
  intro y c w e Q std out ker
  exact ⟨fun ⟨_,h⟩ => realization_forces_pure law dense std out ker h,
    pure_realized law std out ker⟩

end
end IU11121.Spectra.FreshRows
