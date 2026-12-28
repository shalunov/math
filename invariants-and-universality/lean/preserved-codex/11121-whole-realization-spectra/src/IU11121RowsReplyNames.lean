import IU11121RowsForceReplies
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



def ReplyBasis (V : ZFCModel.{0}) (n : ReplyNames V) :=
  PackingKey V n.key ∧ V.AtMost n.box V.omegaOne ∧
    ∃ b c g μ, Data V V.omega n.ground b c g μ ∧ V.Map n.field V.omega c ∧ V.Onto n.field V.omega c

theorem name_failure [Countable V.obj] (gen : Generic it.order G₀)
    {Y b c g μ F : (FinalModel gen).obj}
    (law : Data (FinalModel gen) (FinalModel gen).omega Y b c g μ)
    (bad : StreamFailure (FinalModel gen) Y b c μ F) :
    ∃ n p, ReplyBasis V n ∧ p ∈ G₀ ∧ ForcedReplies it p n := by
  obtain ⟨J,b₀,c₀,g₀,μ₀,P⟩ := Data.for_bits V V.omega
  obtain ⟨a,ma,oa⟩ := field_roster P (V.refl_bound _)
  obtain ⟨f,pk⟩ := packing_key V
  obtain ⟨X,sx,sp⟩ := answer_space V
  have bc : BaseChange V (FinalModel gen) (finalMap gen) := ground_change _ _
  have st : StandardApp (FinalModel gen) := normalized _ _
  have law' := law
  rw [← bc.omega] at law'
  obtain ⟨q,rq⟩ := bc.lift_roster st P law' ma oa
  obtain ⟨r,ans⟩ := bad.answers st law rq.1 rq.2.1
    (sp.lift bc (iteration_omegaOne gen)) (finalMap gen f)
  obtain ⟨t,rfl⟩ := as_name gen Y
  obtain ⟨b',rfl⟩ := as_name gen b
  obtain ⟨c',rfl⟩ := as_name gen c
  obtain ⟨g',rfl⟩ := as_name gen g
  obtain ⟨μ',rfl⟩ := as_name gen μ
  obtain ⟨q',rfl⟩ := as_name gen q
  obtain ⟨F',rfl⟩ := as_name gen F
  obtain ⟨r',rfl⟩ := as_name gen r
  let n : ReplyNames V := ⟨X,f,J,a,t,b',c',g',μ',q',F',r'⟩
  obtain ⟨p,gp,force⟩ := force_replies gen n ⟨law,rq,bad.1,ans⟩
  exact ⟨n,p,⟨pk,sx,b₀,c₀,g₀,μ₀,P,ma,oa⟩,gp,force⟩

theorem SpareMap.lift (sp : SpareMap V h) (bc : BaseChange V W ι) : SpareMap W (ι h) := by
  obtain ⟨m,j,t,p,q,n⟩ := sp
  unfold SpareMap
  rw [← bc.omega]
  refine ⟨bc.map m,bc.injOn m j,ι t,bc.map p,bc.injOn p q,?_⟩
  intro x y mx my
  obtain ⟨u,mu,rfl⟩ := (bc.members _ _).mp mx
  obtain ⟨v,mv,rfl⟩ := (bc.members _ _).mp my
  rw [bc.app m mu,bc.app p mv]
  exact fun e => n _ _ mu mv (bc.inject e)

end
end IU11121.Spectra.FreshRows
