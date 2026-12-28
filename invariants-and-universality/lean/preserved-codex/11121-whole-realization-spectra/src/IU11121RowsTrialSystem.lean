import IU11121RowsStageFrame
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

structure TrialSystem (V : ZFCModel.{0}) (K L I h A : V.obj) : Prop where
  small : V.AtMost I V.omega
  bits : V.AtMost L V.omega
  masks : ∃ a, V.Map h I a
  views : ∃ a, V.Map A I a
  nested : PrefixSet V I h
  row : ∀ i, V.mem i I → TrialRow V K L (V.app h i) (V.app A i)
  within : ∀ i j, V.mem i I → V.mem j I → V.mem i j →
    ∀ n x, V.mem n V.omega → V.mem x K → V.mem (V.app (V.app (V.app A i) n) x) (V.app h j)

theorem BaseChange.ord (bc : BaseChange V W ι) (o : V.Ordinal i) : W.Ordinal (ι i) := by
  refine ⟨bc.transitive o.1,?_,?_⟩
  · intro x mx
    obtain ⟨a,ma,rfl⟩ := (bc.members _ _).mp mx
    exact bc.transitive (o.2.1 _ ma)
  intro x y mx my
  obtain ⟨a,ma,rfl⟩ := (bc.members _ _).mp mx
  obtain ⟨b,mb,rfl⟩ := (bc.members _ _).mp my
  rw [bc.mem,bc.mem]
  exact (o.2.2 _ _ ma mb).imp_left (congrArg ι)

theorem TrialSystem.lift (sys : TrialSystem V K L I h A) (bc : BaseChange V W ι) :
    TrialSystem W (ι K) (ι L) (ι I) (ι h) (ι A) := by
  obtain ⟨_,mh⟩ := sys.masks
  obtain ⟨_,ma⟩ := sys.views
  refine ⟨bc.omega ▸ bc.bound sys.small,bc.omega ▸ bc.bound sys.bits,
    ⟨_,bc.map mh⟩,⟨_,bc.map ma⟩,⟨?_,?_⟩,?_,?_⟩
  · intro i mi
    obtain ⟨u,mu,rfl⟩ := (bc.members _ _).mp mi
    exact bc.ord (sys.nested.1 _ mu)
  · intro i j mi mj ij
    obtain ⟨u,mu,rfl⟩ := (bc.members _ _).mp mi
    obtain ⟨v,mv,rfl⟩ := (bc.members _ _).mp mj
    rw [bc.app mh mu,bc.app mh mv,bc.sub]
    exact sys.nested.2 _ _ mu mv ((bc.mem _ _).mp ij)
  · intro i mi
    obtain ⟨u,mu,rfl⟩ := (bc.members _ _).mp mi
    rw [bc.app mh mu,bc.app ma mu]
    exact (sys.row _ mu).lift bc
  intro i j mi mj ij n x mn mx
  obtain ⟨u,mu,rfl⟩ := (bc.members _ _).mp mi
  obtain ⟨v,mv,rfl⟩ := (bc.members _ _).mp mj
  obtain ⟨a,aω,rfl⟩ := bc.naturals mn
  obtain ⟨b,bk,rfl⟩ := (bc.members _ _).mp mx
  obtain ⟨_,mm⟩ := (sys.row _ mu).mapped
  rw [bc.app ma mu,bc.app mm aω,bc.app ((sys.row _ mu).trials.1 _ aω).1 bk,bc.app mh mv,bc.mem]
  exact sys.within _ _ mu mv ((bc.mem _ _).mp ij) _ _ aω bk

theorem BaseChange.predecessor (bc : BaseChange V W ι) :
    Previous W (ι I) (ι i) (ι j) ↔ Previous V I i j := by
  unfold Previous
  rw [bc.mem,bc.mem]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · exact fun h _ m l t => h _ ((bc.mem _ _).mpr m) ((bc.mem _ _).mpr l) ((bc.mem _ _).mpr t)
  intro h u m l t
  obtain ⟨v,mv,rfl⟩ := (bc.members _ _).mp m
  exact h _ mv ((bc.mem _ _).mp l) ((bc.mem _ _).mp t)

end
end IU11121.Spectra.FreshRows
