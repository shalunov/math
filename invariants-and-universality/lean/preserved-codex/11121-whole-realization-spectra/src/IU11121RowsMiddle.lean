import IU11121RowsFubini
import IU11121RowsAleph
import IU11121RowsGeometry
import IU11121MiddlePatch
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


theorem pair_geometry (law : Law V i b μ p d ρ) (hit : PlaneGeometry V k d ρ X Y) :
    PairGeometry V i b μ d k X Y := by
  intro a ma
  exact ⟨fun no => (hit _ ma).2 fun h => no ((null_plane_iff law ma).mp h),
    fun ae => (hit _ ma).1 ((null_plane_iff law ma).mpr ae)⟩

def MiddlePositive (V : ZFCModel.{0}) (i b μ : V.obj) :=
  ∀ y c w e Q, Standard V.toSets i b y c → Product V.toSets i b y c w e →
    Kernel V.toSets i b y c Q →
    AE V.toSets i b μ (fun z => HasAtom V.toSets y (V.app Q z)) →
    ∃ g, GraphTests V.toSets i b y e μ Q g ∧ Realizes V.toSets i b y w e μ Q g

theorem middle_positive {i b μ p d ρ X Y : W.obj} (pair : RichPair R i b μ p d ρ X Y) :
    MiddlePositive W i b μ := by
  intro y c w e Q std pr ker ae
  obtain ⟨s,r,pg⟩ := pair.2.2.1
  obtain ⟨t,sam⟩ := kernel_sampler pair.1.1 pair.1.2.1 std ker
  obtain ⟨g,_,_,out⟩ := middle_patch pair.1.1 (law_atomless pair.1) pg
    (pair_geometry pair.1 pair.2.2.2.1) std ker sam pr ae
  exact ⟨g,out⟩

theorem middle_random (V : ZFCModel.{0}) [Countable V.obj] :
    ∃ W : ZFCModel.{0}, Countable W.obj ∧ ∃ R : RandomOver V W V.omegaOne,
      Prepared R ∧ R.old V.omegaOne = W.omegaOne ∧
        ∃ i b μ p d ρ X Y, RichPair R i b μ p d ρ X Y ∧
          PairGeometry W i b μ d (R.old V.omegaOne) X Y ∧ MiddlePositive W i b μ := by
  have big : ¬ V.AtMost V.omegaOne V.omega :=
    smaller V.laws.omegaOne_spec.1 V.laws.omegaOne_spec.2.1
  obtain ⟨_,_,_,_,_,_,old,A,G,gen,cnt,prep,i,b,μ,p,d,ρ,_,_,pair⟩ := rich_product V _ big
  exact ⟨_,cnt,_,prep,(random_aleph old A gen).1,i,b,μ,p,d,ρ,_,_,pair,
    pair_geometry pair.1 pair.2.2.2.1,middle_positive pair⟩

end
end IU11121.Spectra.FreshRows
