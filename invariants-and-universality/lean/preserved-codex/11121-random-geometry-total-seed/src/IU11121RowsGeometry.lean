import IU11121RowsSections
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


variable {a₁ i₁ b₁ μ₁ p₁ d₁ ρ₁ X₁ Y₁ U₁ S₁ T₁ F₁ α₁ : W.obj}

def PlaneGeometry (W : ZFCModel.{0}) (K d ρ X Y : W.obj) :=
  ∀ a, W.mem a d →
    (W.app ρ a = W.empty → ∃ h, W.sub h K ∧ W.AtMost h W.omega ∧
      ∀ m, W.mem m K → W.atPair a (W.app X m) (W.app Y m) → W.mem m h) ∧
    (W.app ρ a ≠ W.empty → ∃ m, W.mem m K ∧ W.atPair a (W.app X m) (W.app Y m))

theorem plane_geometry (refl : Reflections R) (pair : Sampled R i₁ X₁ Y₁)
    (lawW : Law W i₁ b₁ μ₁ p₁ d₁ ρ₁) (big : ¬ V.AtMost k V.omega) :
    PlaneGeometry W (R.old k) d₁ ρ₁ X₁ Y₁ := by
  intro a ma
  obtain ⟨l,sub,sm,avoid,hit⟩ := outer_plane refl pair lawW ma
  constructor
  · intro zero
    refine ⟨_,lift_sub R sub,lift_small R sm,?_⟩
    intro m mm meet
    obtain ⟨z,mz,rfl⟩ := (R.membership _ _).mp mm
    exact (lift_mem R _ _).mpr (Classical.byContradiction (fun out => avoid zero _ mz out meet))
  intro pos
  obtain ⟨J,sk,_,inf,out⟩ := whole_free_block (V := V) ⟨V.omega_card,.inl rfl⟩ big sm sub sm
  obtain ⟨m,mm,meet⟩ := hit pos J ⟨inf,sk,fun _ h => (out _ h).1⟩
  exact ⟨_,(lift_mem R _ _).mpr (sk _ mm),meet⟩

def RichPair {V W : ZFCModel.{0}} {k : V.obj}
    (R : RandomOver V W k) (i b μ p d ρ X Y : W.obj) :=
  Law W i b μ p d ρ ∧ Sampled R i X Y ∧
  (∃ S T, PartialGraph W (R.old k) i X Y S T) ∧ PlaneGeometry W (R.old k) d ρ X Y ∧
  ∀ a, W.mem a d → FreshPlane R X Y a ρ ∧ ∀ x, W.mem x i → FreshSection R Y i μ a x

theorem rich_pair (prep : Prepared R) (big : ¬ V.AtMost k V.omega)
    (lawW : Law W i₁ b₁ μ₁ p₁ d₁ ρ₁) :
    ∃ X Y, RichPair R i₁ b₁ μ₁ p₁ d₁ ρ₁ X Y := by
  obtain ⟨X,Y,S,T,pair,gr⟩ := sampled prep lawW.1.1.1
  have refl := prep.2.2.1
  exact ⟨X,Y,lawW,pair,⟨S,T,gr⟩,plane_geometry refl pair lawW big,fun _ ma =>
    ⟨outer_plane refl pair lawW ma,fun _ hx => outer_section prep.2.2.2.1 pair lawW ma hx⟩⟩

open IU16410.CohenRealization

theorem rich_product (V : ZFCModel.{0}) [Countable V.obj] (k : V.obj) (big : ¬ V.AtMost k V.omega) :
    ∃ j x b c f g, ∃ old : Construction V k j x b c f g,
      ∃ P : Presentation (randomOrder V.laws old.complete.2.2.2.1), ∃ G : Set V.obj,
        ∃ gen : Generic (randomOrder V.laws old.complete.2.2.2.1) G,
          Countable (extension P gen).obj ∧ Prepared (randomOver old.complete P gen) ∧
          ∃ i b μ p d ρ X Y, RichPair (randomOver old.complete P gen) i b μ p d ρ X Y := by
  obtain ⟨_,_,_,_,_,_,old,⟨P,G,gen,cw,prep,_⟩,_⟩ := coordinated_product V k
  obtain ⟨i,b,μ,p,d,ρ,law⟩ := prep.2.2.2.2.1
  exact ⟨_,_,_,_,_,_,old,P,G,gen,cw,prep,i,b,μ,p,d,ρ,rich_pair prep big law⟩

end
end IU11121.Spectra.FreshRows
