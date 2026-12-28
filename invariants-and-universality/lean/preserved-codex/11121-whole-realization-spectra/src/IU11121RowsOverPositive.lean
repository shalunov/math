import IU11121RowsGenericOver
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

variable [Countable V.obj] {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

abbrev GroundAt (book : ScaleBook D₀) (mk : V.mem k J)
    (g : Generic (D₀.stages k).forcing G') :=
  extension (book.table.code k mk) g

abbrev fromGround (book : ScaleBook D₀) (mk : V.mem k J)
    (g : Generic (D₀.stages k).forcing G') : V.obj → (GroundAt book mk g).obj :=
  check (book.table.code k mk) g

abbrev FinalModel (gen : Generic D₀.order G₀) := extension D₀.presentation gen
abbrev finalMap (gen : Generic D₀.order G₀) : V.obj → (FinalModel gen).obj :=
  check D₀.presentation gen
abbrev finalFilter (gen : Generic D₀.order G₀) : (FinalModel gen).obj :=
  filterObj D₀.presentation gen

theorem realize_positive (book : ScaleBook D₀) (mk : V.mem k J)
    (sys : TrialSystem V K L I h A)
    (later : ∀ i, V.mem i I → V.mem k i ∨ k = i)
    (hp : D₀.order.valid p) (dom : ∀ i, V.mem i I → Dom V.toSets p i)
    (g : Generic (D₀.stages k).forcing G')
    (pu : Forcing.Prefix V.toSets p k u) (gu : u ∈ G')
    {Y b c d μ S : (GroundAt book mk g).obj}
    (law : Data (GroundAt book mk g) (fromGround book mk g L) Y b c d μ)
    (pos : IU11121.Positive (GroundAt book mk g).toSets b μ S) :
    ∃ G, ∃ gen : Generic D₀.order G, p ∈ G ∧ PrefixFilter D₀ G k = G' ∧
      ∃ ι₀ : (GroundAt book mk g).obj → (FinalModel gen).obj,
        BaseChange (GroundAt book mk g) (FinalModel gen) ι₀ ∧ (∀ x, ι₀ (fromGround book mk g x) = finalMap gen x) ∧
        AtFilter (FinalModel gen) (finalFilter gen) (finalMap gen book.conditions)
          (finalMap gen k) (ι₀ (filterObj (book.table.code k mk) g)) ∧
        ∃ z, InClosure (FinalModel gen) (finalMap gen L) (ι₀ S) z ∧
          SimultaneousRuns (FinalModel gen) (finalFilter gen) (finalMap gen book.conditions)
            (finalMap gen K) (finalMap gen A) (finalMap gen I) (finalMap gen p) z
      := by
  have bc : BaseChange V (GroundAt book mk g) (fromGround book mk g) := ground_change _ _
  have ss : V.sub I J := fun _ m => Supported.dom (J:=J) hp.1.1 (dom _ m)
  have sl := sys.lift bc
  obtain ⟨B,bs,cb,pb,bd⟩ := section_thinning (normalized _ _) law pos
    (bc.ord D₀.ord) ((bc.sub _ _).mpr ss) sl.small sl.nested
  obtain ⟨τ,rfl⟩ := as_name g B
  obtain ⟨q,le,_,pre,hit⟩ := simultaneous_trials book mk sys later hp dom τ
  obtain ⟨G,gen,gq,eq⟩ := generic_over mk g le.1 (pre u pu) gu
  subst G'
  have seed : StageSeed book gen mk L I h τ :=
    ⟨Y,b,c,d,μ,law,cb,pb,fun i mi => (bd _ mi).1⟩
  have fbc : BaseChange V (FinalModel gen) (finalMap gen) := ground_change _ _
  have inside : ContainsFilter V (FinalModel gen) (finalMap gen) G (finalFilter gen) :=
    filter_mem _ _
  obtain ⟨fr⟩ := stage_frame book gen mk fbc (normalized _ _) (visible_all gen mk) inside
  obtain ⟨z,m,ok⟩ := hit G gen gq seed fbc fr.standard inside (fr.read.mpr rfl)
  refine ⟨G,gen,gen.weaker q gq _ le,rfl,fr.lift,fr.base,fr.ground,fr.cut,z,⟨m.1,?_⟩,ok⟩
  intro E fe
  obtain ⟨w,mw,e⟩ := m.2 E fe
  exact ⟨w,(fr.base.sub _ _).mpr bs _ mw,e⟩

end
end IU11121.Spectra.FreshRows
