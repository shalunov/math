import IU11121RowsReflectionClub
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

variable {it : MeasuredIteration V Z V.omegaTwo}

variable {gen : Generic it.order G₀} {θ χ : Formula}

theorem stream_subset (pr : V.Product V.omega V.two X) (ma : V.Map a V.omega V.two) :
    V.sub a X := by
  intro u m
  obtain ⟨n,mn,rfl⟩ := ma.1 _ m
  exact (pr _).mpr ⟨n,_,mn,(ma.2 n mn).1,rfl⟩

theorem BaseChange.streamProduct (bc : BaseChange V W ι) (pr : V.Product V.omega V.two X) :
    W.Product W.omega W.two (ι X) := by
  rw [← bc.omega,← bc.two]
  exact bc.prod pr

theorem BaseChange.subset_ext (bc : BaseChange V W ι)
    (s : W.sub A₁ (ι X)) (t : W.sub H₁ (ι X)) :
    A₁ = H₁ ↔ ∀ x, V.mem x X → (W.mem (ι x) A₁ ↔ W.mem (ι x) H₁) := by
  refine ⟨by rintro rfl _ _;exact Iff.rfl,?_⟩
  intro eq
  apply W.laws.ext
  intro z
  constructor
  · intro m
    obtain ⟨x,mx,rfl⟩ := (bc.members _ _).mp (s _ m)
    exact (eq _ mx).mp m
  intro m
  obtain ⟨x,mx,rfl⟩ := (bc.members _ _).mp (t _ m)
  exact (eq _ mx).mpr m

def MatrixRow (V : ZFCModel.{0}) (T z X a : V.obj) :=
  ∀ x, V.mem x X → (V.mem x a ↔ V.atPair T z x)

theorem matrixRowD (V : ZFCModel.{0}) (T z X a : Nat) :
    V.D (fun s => MatrixRow V (s T) (s z) (s X) (s a)) := by unfold MatrixRow; sets16410

def TagMatrix (step : EmbeddedStep it G₀ gen i κ) (X L : V.obj)
    (T : (extension step.stage step.pref).obj) :=
  ∀ z, V.mem z L → ∀ a, (extension step.stage step.pref).Map a
    (extension step.stage step.pref).omega (extension step.stage step.pref).two →
    (MatrixRow (extension step.stage step.pref) T (check step.stage step.pref z)
      (check step.stage step.pref X) a ↔ step.before a = gen.name z)

theorem ActiveTags.matrix [Countable V.obj] {book : ScaleBook it}
    (tags : ActiveTags it book φ B A i L)
    (code : AboveFormula φ) (lab : TagLabels V it.presentation.carrier B)
    {step : EmbeddedStep it G₀ gen i κ} (pr : V.Product V.omega V.two X)
    (table : PrefixTable step (.mem 1 0) τ X L) : ∃ T, TagMatrix step X L T := by
  obtain ⟨T,read⟩ := table
  refine ⟨T,?_⟩
  intro z mz a ma
  let W := extension it.presentation gen
  have bc := ground_change step.stage step.pref
  have bw := ground_change it.presentation gen
  have sub : W.sub (gen.name z) (check it.presentation gen X) := by
    obtain ⟨_,_,_,_,_,_,_,tag,_⟩ := (tags _).mp mz
    intro u m
    obtain ⟨n,x,mn,mx,_,rfl⟩ := (tag_members book code lab tag gen u).mp m
    exact (bw.mem _ _).mpr ((pr _).mpr ⟨n,x,mn,mx,rfl⟩)
  rw [bw.subset_ext (stream_subset (bw.streamProduct pr) (step.base.stream ma)) sub]
  have e (x) (mx : V.mem x X) :
      (extension step.stage step.pref).mem (check step.stage step.pref x) a ↔
        W.mem (check it.presentation gen x) (step.before a) := by
    rw [← step.ground]
    exact (step.base.mem _ _).symm
  constructor
  · intro h x mx
    exact (e x mx).symm.trans ((h _ ((bc.mem _ _).mpr mx)).trans (read z x mz mx))
  intro h u mu
  obtain ⟨x,mx,rfl⟩ := (bc.members _ _).mp mu
  exact (e x mx).trans ((h x mx).trans (read z x mz mx).symm)

end
end IU11121.Spectra.FreshRows
