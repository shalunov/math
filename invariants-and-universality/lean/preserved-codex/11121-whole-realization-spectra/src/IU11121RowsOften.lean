import IU11121RowsViolation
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

def Often (V : ZFCModel.{0}) (b μ : V.obj) (P : V.obj → Prop) :=
  ∀ S, IU11121.Positive V.toSets b μ S → ∃ x, V.mem x S ∧ P x

theorem Often.mono (a : Often V b μ P₀) (t : ∀ x, P₀ x → Q₁ x) :
    Often V b μ Q₁ := by
  intro S pos
  obtain ⟨x,m,p⟩ := a S pos
  exact ⟨x,m,t x p⟩

theorem Often.off (a : Often V b μ P₀) (pr : Probability V.toSets X b μ)
    (m : V.mem S b) (s : ∀ x, V.mem x X → (V.mem x S ↔ ¬ P₀ x)) : V.app μ S = V.empty := by
  by_contra h
  obtain ⟨x,mx,p⟩ := a S ⟨m,h⟩
  exact ((s x (event_subset pr.1 m _ mx)).mp mx) p

theorem Often.ae (a : Often V b μ P₀) (pr : Probability V.toSets X b μ)
    (obs : IU11122.Observed V X b P₀) : AE V.toSets X b μ P₀ := by
  obtain ⟨S,m,s⟩ := obs_not pr.1 obs
  exact ⟨S,m,a.off pr m s,fun x mx h => Classical.byContradiction
    (fun np => h ((s x mx).mpr np))⟩

theorem Question.often (d : Question V X V.omega Q₂)
    (pr : Probability V.toSets X b μ)
    (obs : ∀ i, V.mem i V.omega → IU11122.Observed V X b (Q₂ i))
    (m : ∀ i, V.mem i V.omega → Often V b μ (Q₂ i)) :
    Often V b μ (fun x => ∀ i, V.mem i V.omega → Q₂ i x) := by
  obtain ⟨f,mf,e⟩ := d.neg.event_map (fun i mi => obs_not pr.1 (obs _ mi))
  obtain ⟨S,ms,un⟩ := union_event pr.1 mf
  have zero := (null_sequence pr mf (fun i mi => (m i mi).off pr (mf.2 _ mi).1 (e _ mi)) un).2
  intro T pos
  by_contra no
  apply pos.2
  have sub : V.sub T S := by
    intro x mx
    by_contra h
    apply no
    refine ⟨x,mx,fun i mi => Classical.byContradiction fun np => h ((un _).mpr ?_)⟩
    exact ⟨i,mi,(e i mi x (event_subset pr.1 pos.1 x mx)).mpr np⟩
  have co := IU11122.measure_mono pr pos.1 ms sub
  rw [zero] at co
  exact empty_bound (V := V) co

end
end IU11121.Spectra.FreshRows
