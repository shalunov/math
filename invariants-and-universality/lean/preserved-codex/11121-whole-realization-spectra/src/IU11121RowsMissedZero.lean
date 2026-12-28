import IU11121RowsMissedPlane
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


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

variable {R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop}

variable {R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop}

variable {G' : Set V.obj} {U₃ X₃ Y₃ F₃ : W.obj}

variable {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

open IU11121 (Ratio PosRat RatLT Inc FiniteSubset Cylinder Generated Diff UnionSeq)

open IU11121 (Probability UnionOf AE)
open IU11122 (Observed obs_congr obs_not obs_and obs_const obs_imp)
variable {P₀ Q₁ : V.obj → Prop} {Q₂ Q₃ : V.obj → V.obj → Prop}

open IU11121 (Meas Pre ProdSet FirstMarginal)

theorem missed_zero (law : Law V i B ν p d ρ) (r : RankMirror V X b μ i B ν l f)
    (meet : MeetsPositive V b μ H) (program : FieldProgram V X b μ H h q v)
    (ma : V.mem A d)
    (read : ∀ x y, V.mem x i → V.mem y i →
      (V.atPair A x y ↔ MissedBy V h v (V.app f x) (V.app f y))) :
    V.app ρ A = V.empty := by
  obtain ⟨E,mE,eE⟩ := positive_sections law ma
  refine slices_to_null law ma ⟨E,mE,?_,fun x mx h =>
    Classical.byContradiction fun n => h ((eE x).mpr ⟨mx,n⟩)⟩
  by_contra bad
  have hit : Often V b μ (fun x => V.mem x H) := meet
  obtain ⟨x,mx,hx⟩ := r.up hit _ ⟨mE,bad⟩
  obtain ⟨mi,n⟩ := (eE _).mp mx
  obtain ⟨g,mg,sg⟩ := sections law.1.2.1.1 law.2.1 ma
  apply n
  refine ⟨_,sg x mi,?_⟩
  by_contra pos
  have ok := program.covered (r.2.2.1.1.2 _ mi).1 hx
  obtain ⟨y,my,no⟩ := r.up ok _ ⟨(mg.2 _ mi).1,pos⟩
  obtain ⟨iy,c⟩ := (sg x mi _).mp my
  exact no ((read _ _ mi iy).mp c)

theorem missed_transpose (law : Law V i B ν p d ρ) (r : RankMirror V X b μ i B ν l f)
    (meet : MeetsPositive V b μ H) (program : FieldProgram V X b μ H h q v)
    (ma : V.mem A d)
    (read : ∀ x y, V.mem x i → V.mem y i →
      (V.atPair A x y ↔ MissedBy V h v (V.app f x) (V.app f y))) :
    AE V.toSets i B ν (fun z => AE V.toSets X b μ (fun x => ¬ MissedBy V h v x (V.app f z))) := by
  obtain ⟨w,mw,fl⟩ := transpose_meas law
  obtain ⟨C,mc,pc⟩ := mw.2 A ma
  have sw (x y) (mx : V.mem x i) (my : V.mem y i) : V.atPair C x y ↔ V.atPair A y x := by
    change V.mem (V.ordered x y) C ↔ V.mem (V.ordered y x) A
    rw [pc,and_iff_right ((prod_mem law.2.1.1).mpr ⟨mx,my⟩),fl x y mx my]
  have zero := (transpose_mass law ma mc sw).symm.trans
    (missed_zero law r meet program ma read)
  obtain ⟨E,mE,eE,s⟩ := null_to_slices law mc zero
  refine ⟨E,mE,eE,?_⟩
  intro z mz no
  obtain ⟨S,sec,emp⟩ := s z mz no
  obtain ⟨g,mg,sg⟩ := sections law.1.2.1.1 law.2.1 mc
  have ms : V.mem S B := section_eq (sg z mz) sec ▸ (mg.2 _ mz).1
  apply r.down (P₀ := fun x => ¬ MissedBy V h v x (V.app f z))
  exact ⟨S,ms,emp,fun x mx n bad =>
    n ((sec x).mpr ⟨mx,(sw z x mz mx).mpr ((read _ _ mx mz).mpr bad)⟩)⟩

end
end IU11121.Spectra.FreshRows
