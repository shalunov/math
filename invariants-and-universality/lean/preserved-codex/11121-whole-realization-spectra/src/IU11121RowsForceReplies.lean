import IU11121RowsReplyCode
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

variable [Countable V.obj] 

structure ReplyNames (V : ZFCModel.{0}) where
  box : V.obj
  key : V.obj
  ground : V.obj
  field : V.obj
  tape : V.obj
  events : V.obj
  clopens : V.obj
  charge : V.obj
  mass : V.obj
  roster : V.obj
  target : V.obj
  answers : V.obj

def HasReplies (gen : Generic it.order G₀) (n : ReplyNames V) :=
  ReplySystem (FinalModel gen) (finalMap gen n.box) (finalMap gen n.key)
    (finalMap gen n.ground) (finalMap gen n.field) (FinalModel gen).omegaOne
    (gen.name n.tape) (gen.name n.events) (gen.name n.clopens) (gen.name n.charge)
    (gen.name n.mass) (gen.name n.roster) (gen.name n.target) (gen.name n.answers)

def ForcedReplies (it : MeasuredIteration V Z V.omegaTwo) (p : V.obj) (n : ReplyNames V) :=
  ∀ {G} (gen : Generic it.order G), p ∈ G → HasReplies gen n

theorem force_replies (gen : Generic it.order G₀) (n : ReplyNames V)
    (yes : HasReplies gen n) : ∃ p ∈ G₀, ForcedReplies it p n := by
  let P := it.presentation
  obtain ⟨x,cx⟩ := labels_total V P.carrier n.box
  obtain ⟨f,cf⟩ := labels_total V P.carrier n.key
  obtain ⟨j,cj⟩ := labels_total V P.carrier n.ground
  obtain ⟨a,ca⟩ := labels_total V P.carrier n.field
  obtain ⟨o,co⟩ := labels_total V P.carrier V.omegaOne
  let r := push x (push f (push j (push a (push o (push n.tape (push n.events (push n.clopens
    (push n.charge (push n.mass (push n.roster (push n.target (V.env n.answers))))))))))))
  obtain ⟨φ,t⟩ := UniversalCode.replyScriptC 0 1 2 3 4 5 6 7 8 9 10 11 12
  have spec (G) (g : Generic it.order G) : φ.holds g.mem (g.name ∘ r) ↔ HasReplies g n := by
    unfold HasReplies finalMap FinalModel
    rw [← iteration_omegaOne g,check_eq P g cx,check_eq P g cf,check_eq P g cj,
      check_eq P g ca,check_eq P g co]
    exact (t _ (normalized P g) _).trans replyScript_iff
  obtain ⟨p,gp,l⟩ := (gen.truth r φ).mp ((spec _ gen).mpr yes)
  exact ⟨p,gp,fun {_} g m => (spec _ g).mp ((g.truth r φ).mpr ⟨p,m,l⟩)⟩

end
end IU11121.Spectra.FreshRows
