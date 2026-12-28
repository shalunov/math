import RelayAlignBase
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

theorem Reindex.aligned_word [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (req : ∀ θ ∈ priorRequests, θ ∈ forms)
    (c : Cut V P (V.app f V.omegaTwo) Y) (m : V.mem p P) (a : V.mem p A)
    (M : Presentation (internalOrder sys.iter.orderOn)) (y : V.mem M.edges A)
    (t : V.mem τ A) (h : realOn M τ p) :
    let N := Cross.graph (cut_order sys.iter.orderOn c)
    ∃ q K σ Z α, V.mem q Y ∧ boundedRows V A Y K ∧ namesRows V A f Y K σ ∧
      cutRecords V P L A U f f V.omega V.empty V.empty V.omegaTwo q K ∧
      flatDigits V Y Z α ∧ wordIn N A f K σ τ α q P L ∧
      recordsBefore N U f P L σ q p ∧
      necessary V P L q (fun G => p ∈ projectedHit V K G) := by
  intro N
  obtain ⟨q,K,q₀,k₀,trace,l⟩ := w.aligned_whole sys req c m a
  obtain ⟨σ,s⟩ := name_rows w.pick.1.c Y K
  have n : namesRows V A f N.carrier K σ := by dsimp [N]; rwa [graph_carrier]
  obtain ⟨X,r⟩ := check_relation V M.carrier A
  obtain ⟨Z,z⟩ := digits_ground V A M.edges X K τ Y
  obtain ⟨α,d⟩ := flat_name V Y Z
  refine ⟨q,K,σ,Z,α,q₀,k₀,s,trace,d,?_,?_,?_⟩
  · intro I g i J e
    obtain ⟨u,j⟩ := l _ g i
    have v : Visible e (g.name σ) (ownFilter V A f J) := rows_visible n g (fun _ _ => Iff.rfl)
    obtain ⟨x₀,h₀⟩ := w.full_slice sys.iter M y u
    have b := h₀.real v w.prod w.pick.2.1 x₀ t j h
    have d' : flatDigits V N.carrier Z α := by dsimp [N]; rwa [graph_carrier]
    have eq := d'.match_real g b (fun _ n =>
      h₀.digits_read v w.prod w.pick.2.1 x₀ t r z k₀ n)
    exact ⟨u,v,eq.symm ▸ b,eq⟩
  · intro I g i
    obtain ⟨u,l₀⟩ := l _ g i
    have g₀ := w.own_rows w.height (whole sys.iter) u
    have v := rows_visible (I := projectedHit V K I) n g (fun _ _ => Iff.rfl)
    exact ⟨_,g₀,v,(own_iff w.pick.1.c a).mpr l₀⟩
  intro o G g u
  have j := segment_generic sys.iter (w.time_in w.height (.inr rfl)) c g
  have e := (l _ j ⟨u,q₀⟩).2
  rwa [k₀.cut G] at e

end IU13B2.Dyadic.InternalTree.Loom
