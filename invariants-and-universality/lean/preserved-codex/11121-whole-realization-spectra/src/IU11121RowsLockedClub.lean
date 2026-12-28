import IU11121RowsWideTable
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

variable {book' : ScaleBook it} {gi : Generic it.order G₀}

structure LockedTable (it : MeasuredIteration V Z V.omegaTwo)
    (i X τ L U : V.obj) (ψ : Formula) : Prop where
  stage : V.mem i V.omegaTwo
  cells : V.Product V.omega V.two U
  outputs : OutputFormula ψ
  full : V.Cofinality V.omegaOne i → ∀ {G} (gen : Generic it.order G)
    (step : EmbeddedStep it G gen i .random), StreamTags step L
  small : ∀ {G} (gen : Generic it.order G) z, V.mem z L →
    (FinalModel gen).sub (gen.name z) (finalMap gen U)
  inputs : ∀ z x, V.mem z L → V.mem x U →
    DecidedBy V (.mem 1 0) it.presentation.carrier it.presentation.edges τ z x i
  bits : ∀ z x, V.mem z L → V.mem x X →
    DecidedBy V ψ it.presentation.carrier it.presentation.edges τ z x i

theorem locked_club [Countable V.obj] (book : ScaleBook it) (gch : V.GCH)
    (sx : V.AtMost X V.omegaOne) (τ : V.obj) :
    ∃ C, Forcing.Club V.toSets V.omegaTwo C ∧
      ∀ i, V.mem i C → ∃ L U ψ, LockedTable it i X τ L U ψ := by
  obtain ⟨A,alph⟩ := stem_alphabet V
  obtain ⟨B,lab⟩ := tag_labels V it.presentation.carrier
  obtain ⟨φ,code⟩ := UniversalCode.aboveC 0 1
  obtain ⟨ψ,out⟩ := output_formula
  obtain ⟨U,pr⟩ := V.cartesian V.omega V.two
  have two : V.mem V.two V.omega := V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  have su := prod_size (V:=V) ⟨V.omega_card,.inl rfl⟩ pr (V.refl_bound _)
    (sub_bound (V.omega_ord.1 _ two))
  obtain ⟨f,mf,df⟩ := decision_map book gch alph su φ (.mem 1 0) B τ
  obtain ⟨g,mg,dg⟩ := wide_map book gch alph sx φ ψ B τ
  obtain ⟨C,cC,read⟩ := triple_club mf mg mg
  refine ⟨C,cC,?_⟩
  intro i m
  have mi := cC.1 _ m
  obtain ⟨p,q,_⟩ := read i m
  obtain ⟨L,t⟩ := active_tags book φ B A i
  refine ⟨L,U,ψ,mi,pr,out,fun cf _ _ step => t.full gch mi cf alph code lab step,?_,
    fun _ _ => t.bounded mi mf df p,fun _ _ => t.bounded mi mg dg q⟩
  intro G gen z mz u mu
  obtain ⟨_,_,_,_,_,_,_,tag,_⟩ := (t _).mp mz
  obtain ⟨n,x,mn,mx,_,rfl⟩ := (tag_members book code lab tag gen u).mp mu
  exact ((ground_change it.presentation gen).mem _ _).mpr ((pr _).mpr ⟨n,x,mn,mx,rfl⟩)

end
end IU11121.Spectra.FreshRows
