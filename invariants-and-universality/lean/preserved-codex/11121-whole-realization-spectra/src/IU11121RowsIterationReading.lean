import IU11121RowsQueryContradiction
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

variable {D' Y' F' y' r' S' : W.obj}

variable {names : ReplyNames V}

variable [Countable V.obj] {ei : V.mem i V.omegaTwo}
  {pre : Generic (it.stages i).forcing G'}
  {l' : (GroundAt book' ei pre).obj → (FinalModel gi).obj}
  {z' : (FinalModel gi).obj}

variable {h₄ E₄ S₄ H₄ Y₄ b₄ c₄ g₄ μ₄ a₄ v₄ t₄ u₄ D₄ y₄ : (GroundAt book' ei pre).obj}

theorem no_stream_failure (it : MeasuredIteration V Z V.omegaTwo) (std : StandardApp V)
    (gch : V.GCH) (split : Forcing.Split V.toSets Z) (gen : Generic it.order G₀)
    {Y b c g μ F : (FinalModel gen).obj}
    (law : Data (FinalModel gen) (FinalModel gen).omega Y b c g μ)
    (bad : StreamFailure (FinalModel gen) Y b c μ F) : False := by
  obtain ⟨n,p,basis,gp,force⟩ := name_failure gen law bad
  obtain ⟨book⟩ := calibration_table it
  obtain ⟨C,club,read⟩ := locked_club book gch basis.2.1 n.answers
  obtain ⟨i,mc,cf,kind⟩ := (Forcing.both_stages _ split C club).1
  have ei := club.1 _ mc
  have rnd : V.mem i Z := by
    by_contra no
    simp only [Forcing.kind,ite_eq_right no] at kind
    contradiction
  obtain ⟨L,U,ψ,lk⟩ := read _ mc
  obtain ⟨s,h,τ,I,B,D,R,T,Q,bits⟩ := target_bits std book gen ei rnd force gp
  obtain ⟨u,pu,valid,_⟩ := bits.valid.1.2 i ei
  obtain ⟨G,gu,pre,_⟩ := presented_extension (book.table.code i ei) valid
  let M := GroundAt book ei pre
  have bc : BaseChange V M (fromGround book ei pre) := ground_change _ _
  obtain ⟨X,d,e,f,ν,P⟩ := Data.for_bits M M.omega
  obtain ⟨_,_,_,_,V₀,ma,oa⟩ := basis.2.2
  have P' := P
  rw [← bc.omega] at P'
  obtain ⟨a,r⟩ := bc.lift_roster (normalized _ _) V₀ P' ma oa
  obtain ⟨S,h',E',v,t,pred⟩ := bits.predict std rnd pu gu P r.2.1
  exact pred.impossible basis P r lk cf rnd

theorem iteration_reading (it : MeasuredIteration V Z V.omegaTwo) (std : StandardApp V)
    (gch : V.GCH) (split : Forcing.Split V.toSets Z) (gen : Generic it.order G₀)
    {K X b c g μ Y e t u ν p q : (FinalModel gen).obj}
    (sq : ProdSet (FinalModel gen).toSets (FinalModel gen).two (FinalModel gen).omega K)
    (P : Data (FinalModel gen) K X b c g μ)
    (Q : Data (FinalModel gen) (FinalModel gen).omega Y e t u ν)
    (left : Axis (FinalModel gen) K X Y (FinalModel gen).empty p) :
    StreamReading (FinalModel gen) X b μ Y e p q := by
  by_contra bad
  obtain ⟨F,fail⟩ := stream_failure (normalized _ _) sq P Q (stream_size it gch split gen Q.alg.1)
    left bad
  exact no_stream_failure it std gch split gen Q fail

end
end IU11121.Spectra.FreshRows
