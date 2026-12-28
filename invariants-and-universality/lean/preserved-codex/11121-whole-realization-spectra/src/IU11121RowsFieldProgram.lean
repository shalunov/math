import IU11121RowsPrefixLaw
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

def FieldProgram (V : ZFCModel.{0}) (X b μ H h q v : V.obj) :=
  V.Map v V.omega b ∧ ∀ S, IU11121.Positive V.toSets b μ S →
    ∃ test : V.obj → Prop, FieldRule V h μ q test ∧
      (∀ x, V.mem x X → V.mem x H → ∃ i, V.mem i V.omega ∧ test i ∧ V.mem x (V.app h i)) ∧
      ∀ i j k, V.mem i V.omega → V.mem j V.omega → V.mem k V.omega →
        ∃ z, V.mem z S ∧ (V.mem z (V.app v i) ↔ test i) ∧
          (V.mem z (V.app v j) ↔ test j) ∧ (V.mem z (V.app v k) ↔ test k)

theorem ReadsAt.matches_test {P₀ : V.obj → Prop} {p₀ : Prop}
    {pt : WindowPoint V W ι J H H₁} (a : ReadsAt pt P₀ p₀) :
    LocalTruth V W ι J H H₁ (fun z => P₀ z ↔ p₀) := by
  by_cases t : p₀
  · exact (a.2.mpr t).mono (fun _ _ m => iff_of_true m t)
  exact (a.neg.2.mpr t).mono (fun _ _ m => iff_of_false m t)

variable [Countable V.obj]

theorem PrefixProgram.field (g : Generic (D₀.stages k).forcing G')
    {v : (GroundAt book mk g).obj}
    (pgr : PrefixProgram book mk g s f τ (g.name X) (g.name b) (g.name μ) v)
    (idf : ∀ n, V.mem n V.omega → V.app f n = n)
    (force : ForcedCover book s k X H h μ q τ) :
    FieldProgram (GroundAt book mk g) (g.name X) (g.name b) (g.name μ) (g.name H)
      (g.name h) (g.name q) v := by
  refine ⟨pgr.1,?_⟩
  intro S pos
  obtain ⟨U,sub,_,G,gen,gs,eq,lift,bc,gr,hf,z,pt,_,read⟩ := pgr.2 S pos
  subst G'
  have inside : ContainsFilter V (FinalModel gen) (finalMap gen) G (finalFilter gen) := filter_mem _ _
  let fr : StageFrame book gen mk (FinalModel gen) (finalMap gen) (finalFilter gen) :=
    ⟨ground_change _ _,normalized _ _,G,visible_all gen mk,inside,lift,bc,gr,hf⟩
  let M := GroundAt book mk g
  let test (i : M.obj) := gen.mem (lift i) (gen.name τ)
  have rule := (bc.roster (normalized _ _) (normalized _ _)).mp
    (fr.cover.mp (force G gen gs))
  refine ⟨test,rule.1,rule.2,?_⟩
  have match1 (i) (mi : M.mem i M.omega) :
      LocalTruth M (FinalModel gen) lift M.omega U z (fun w => M.mem w (M.app v i) ↔ test i) := by
    have old : BaseChange V M (fromGround book mk g) := ground_change _ _
    obtain ⟨n,mn,rfl⟩ := old.naturals mi
    have a := (read n mn).matches_test
    rw [idf n mn,← gr] at a
    exact a
  intro i j k mi mj mk
  obtain ⟨w,mw,t⟩ := ((match1 _ mi).both ((match1 _ mj).both (match1 _ mk) bc) bc).get pt
  exact ⟨w,sub _ mw,t⟩

end
end IU11121.Spectra.FreshRows
