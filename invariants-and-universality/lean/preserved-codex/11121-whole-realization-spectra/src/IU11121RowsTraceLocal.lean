import IU11121RowsFailureTest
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

variable {it : MeasuredIteration V Z V.omegaTwo}

open IU11121 (Meas Pre ProdSet Probability UnionOf)

variable {Z' b' c' g' μ' O₁ a' : W.obj}

theorem BaseChange.old_approx (h : BaseChange V W ι) (sp : Space V J X)
    (sp' : Space W (ι J) Z') (mw : W.mem x₁ Z') (fin : FiniteSubset W.toSets A₁ (ι J)) :
    ∃ x, V.mem x X ∧ ∀ j, W.mem j A₁ → W.app (ι x) j = W.app x₁ j := by
  obtain ⟨K,kj,rfl⟩ := h.finite_sub fin.1 fin.2
  obtain ⟨u,mu,eu⟩ := restrict_map (V := W) ((sp' _).mp mw) fin.1
  rw [← h.two] at mu
  obtain ⟨a,ma,rfl⟩ := h.finite_map fin.2 mu
  obtain ⟨x,mx,padEq⟩ := pad (V := V) kj ma
  refine ⟨x,(sp _).mpr mx,?_⟩
  intro j mj
  obtain ⟨i,mi,rfl⟩ := (h.members _ _).mp mj
  rw [h.app mx (kj _ mi),← eu _ mj,h.app ma mi,(padEq _ (kj _ mi)).1 mi]

theorem BaseChange.local_imp (h : BaseChange V W ι) (sp : Space V J X)
    (sp' : Space W (ι J) Z') (a : Local W (ι J) Z' A₁) (b : Local W (ι J) Z' O₁)
    (sub : ∀ x, V.mem x X → W.mem (ι x) A₁ → W.mem (ι x) O₁) : W.sub A₁ O₁ := by
  obtain ⟨K,fin,ca,cb⟩ := simultaneous a b
  intro w mw
  obtain ⟨x,mx,e⟩ := h.old_approx sp sp' (a.1 _ mw) fin
  have wx := h.bit_space sp sp' (show V.sub X X from fun _ m => m) _ ((h.mem _ _).mpr mx)
  exact (ctrl_app sp' fin.1 cb wx (a.1 _ mw) e).mp
    (sub x mx ((ctrl_app sp' fin.1 ca wx (a.1 _ mw) e).mpr mw))

theorem BaseChange.up_local (h : BaseChange V W ι) (sp : Space V J X)
    (sp' : Space W (ι J) Z') (evt : Local V J X A) :
    ∃ B, Local W (ι J) Z' B ∧ ∀ x, V.mem x X → (W.mem (ι x) B ↔ V.mem x A) := by
  obtain ⟨ax,K,fin,ctl⟩ := evt
  obtain ⟨B,nb⟩ := neighborhood W Z' (ι A) (ι K)
  have sz := h.bit_space sp sp' ax
  have sub := (h.sub _ _).mpr fin.1
  refine ⟨B,⟨fun _ m => ((nb _).mp m).1,_,⟨sub,h.finite fin.2⟩,(nb.control sz).2⟩,?_⟩
  intro x mx
  refine ⟨fun m => ?_, fun m => (nb.control sz).1 _ ((h.mem _ _).mpr m)⟩
  obtain ⟨y,my,eq⟩ := (nb.read sp' sz sub ((nb _).mp m).1).mp m
  obtain ⟨z,mz,rfl⟩ := (h.members _ _).mp my
  refine (ctrl_app sp fin.1 ctl (ax _ mz) mx ?_).mp mz
  intro i mi
  have e := eq _ ((h.mem _ _).mpr mi)
  rw [h.app ((sp _).mp (ax _ mz)) (fin.1 _ mi),h.app ((sp _).mp mx) (fin.1 _ mi)] at e
  exact h.inject e

end
end IU11121.Spectra.FreshRows
