import IU11121RowsCompileBits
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

variable {test : V.obj → V.obj → Prop}

theorem CompiledBits.realize (bits : CompiledBits D₀ book s h τ I B C R T Q)
    (mk : V.mem k J) (std : StandardApp V) (pair : V.Product V.omega V.omega K)
    (ss : V.sub E I) (later : ∀ i, V.mem i E → V.mem k i ∨ k = i)
    (pu : Forcing.Prefix V.toSets s k u) :
    ∃ b a A, TrialIndex V K V.omega E b a A ∧
      ∀ G' (g : Generic (D₀.stages k).forcing G'), u ∈ G' →
    ∀ {Y b c d μ S : (GroundAt book mk g).obj},
    Data (GroundAt book mk g) (GroundAt book mk g).omega Y b c d μ →
    IU11121.Positive (GroundAt book mk g).toSets b μ S →
    ∃ G, ∃ gen : Generic D₀.order G, s ∈ G ∧ PrefixFilter D₀ G k = G' ∧
      ∃ ι₀ : (GroundAt book mk g).obj → (FinalModel gen).obj,
        BaseChange (GroundAt book mk g) (FinalModel gen) ι₀ ∧ (∀ x, ι₀ (fromGround book mk g x) = finalMap gen x) ∧
        AtFilter (FinalModel gen) (finalFilter gen) (finalMap gen book.conditions)
          (finalMap gen k) (ι₀ (filterObj (book.table.code k mk) g)) ∧
        ∃ z, InClosure (FinalModel gen) (FinalModel gen).omega (ι₀ S) z ∧
          BoardDecoding (FinalModel gen) (finalFilter gen) (finalMap gen book.conditions)
            (finalMap gen J) (finalMap gen C) (finalMap gen R) (finalMap gen T)
            (finalMap gen A) (finalMap gen E) z ∧
          ∀ n, V.mem n V.omega →
            (gen.mem (finalMap gen (V.app h n)) (gen.name τ) ↔
              Posted (FinalModel gen) (BoardStem (FinalModel gen) (finalFilter gen)
                (finalMap gen book.conditions) (finalMap gen J)) (finalMap gen Q) (finalMap gen n)) := by
  have valid : D₀.order.valid s := by
    obtain ⟨_,_,_,_,_,_,_,_,_,fus,_⟩ := bits.run
    exact fus.valid
  obtain ⟨b,a,A,pack,run⟩ := packed_realization book mk std
    (ZFCModel.trans (sub_bound ss) bits.small) pair later valid
    (fun _ m => (bits.dom _).mpr (ss _ m)) pu
  refine ⟨b,a,A,pack,?_⟩
  intro G' g gu Y b c d μ S law pos
  obtain ⟨G,gen,gs,ge,ι₀,pc,lift,hf,z,mz,hits⟩ := run _ g gu law pos
  have bc : BaseChange V (FinalModel gen) (finalMap gen) := ground_change _ _
  have inside : ContainsFilter V (FinalModel gen) (finalMap gen) G (finalFilter gen) :=
    filter_mem _ _
  exact ⟨G,gen,gs,ge,ι₀,pc,lift,hf,z,mz,
    bits.decode gen gs ss pack pair bc (normalized _ _) inside (bc.omega.symm ▸ mz.1) hits,
    bits.in_model gen gs bc (normalized _ _) inside⟩

end
end IU11121.Spectra.FreshRows
