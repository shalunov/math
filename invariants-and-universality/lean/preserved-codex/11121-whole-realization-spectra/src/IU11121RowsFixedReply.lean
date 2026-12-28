import IU11121RowsPredictTarget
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

omit [Countable V.obj] in
theorem FixedOutput.reply
    (fx : FixedOutput it book' ei pre names.box names.answers y₄ D₄)
    (my : (GroundAt book' ei pre).Map y₄ (GroundAt book' ei pre).omega
      (GroundAt book' ei pre).two)
    (ge : PrefixFilter it G₀ i = G') (has : HasReplies gi names)
    (bl : BaseChange (GroundAt book' ei pre) (FinalModel gi) l')
    (gr : ∀ x, l' (fromGround book' ei pre x) = finalMap gi x) :
    Reply (FinalModel gi) (gi.name names.tape) (gi.name names.events) (gi.name names.mass)
      (gi.name names.roster) (l' (fromGround book' ei pre names.key)) (FinalModel gi).omegaOne
      (gi.name names.target) (l' y₄) (l' D₄) := by
  obtain ⟨law,_,_,ar⟩ := has
  have eq := fx.2 gi ge l' bl gr _ law.alg.1 ar.1
  have e := ar
  rw [← gr names.key] at e
  exact e.reply law.alg.1 bl my eq

omit [Countable V.obj] in
theorem ReplyBasis.agrees (basis : ReplyBasis V names)
    (law : Data (GroundAt book' ei pre) (GroundAt book' ei pre).omega Y₄ b₄ c₄ g₄ μ₄)
    (r : RosterLift (GroundAt book' ei pre) Y₄ c₄ (fromGround book' ei pre names.ground)
      (fromGround book' ei pre names.field) a₄)
    (has : HasReplies gi names) (bl : BaseChange (GroundAt book' ei pre) (FinalModel gi) l')
    (gr : ∀ x, l' (fromGround book' ei pre x) = finalMap gi x) :
    AgreesField (GroundAt book' ei pre) (FinalModel gi) l' Y₄ a₄ (gi.name names.roster) := by
  let M := GroundAt book' ei pre
  have bc : BaseChange V M (fromGround book' ei pre) := ground_change _ _
  have bw : BaseChange V (FinalModel gi) (finalMap gi) := ground_change _ _
  obtain ⟨_,_,_,_,_,_,P,ma,_⟩ := basis
  obtain ⟨Q,r',_⟩ := has
  have m := r.1
  have m' := r'.1
  rw [← bc.omega] at law
  rw [← bw.omega] at Q
  exact AgreesField.chain bc bl gr P.alg.1 law.alg.1 Q.alg.1
    (r.agrees bc ma) (r'.agrees bw ma)
    (fun _ k => (law.led.1 _).mp (m.2 _ k).1)
    (fun _ k => (Q.led.1 _).mp (m'.2 _ k).1)

end
end IU11121.Spectra.FreshRows
