import RelayAlignRoot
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

structure Written (M : Presentation O) (A f Y K p q τ α σ X Z : V.obj) : Prop where
  digits : V.Rel V.omega Y Z (codeDigit V A M.edges X K τ)
  checks : V.Rel A A X (Checked V M.carrier)
  flat : flatDigits V Y Z α
  bounded : boundedRows V A Y K
  name : namesRows V A f Y K σ
  readable : realOn M τ p
  old : V.mem M.edges A
  input : V.mem τ A
  point : V.mem p A
  start : V.mem q Y

theorem Reindex.written [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (req : ∀ θ ∈ priorRequests, θ ∈ forms)
    (c : Cut V P (V.app f V.omegaTwo) Y) (m : V.mem p P) (a : V.mem p A)
    (M : Presentation (internalOrder sys.iter.orderOn)) (y : V.mem M.edges A)
    (t : V.mem τ A) (h : realOn M τ p) :
    let N := Cross.graph (cut_order sys.iter.orderOn c)
    ∃ q K σ X Z α, Written M A f Y K p q τ α σ X Z ∧
      cutRecords V P L A U f f V.omega V.empty V.empty V.omegaTwo q K ∧
      realOn N α q ∧
      ∀ I, Generic (internalOrder (cut_order sys.iter.orderOn c)) I → q ∈ I →
        LocalFilter V P L A (projectedHit V K I) ∧ p ∈ projectedHit V K I := by
  intro N
  obtain ⟨q,K,q₀,k₀,trace,l⟩ := w.aligned_whole sys req c m a
  obtain ⟨σ,s⟩ := name_rows w.pick.1.c Y K
  obtain ⟨X,r⟩ := check_relation V M.carrier A
  obtain ⟨Z,z⟩ := digits_ground V A M.edges X K τ Y
  obtain ⟨α,d⟩ := flat_name V Y Z
  refine ⟨q,K,σ,X,Z,α,⟨z,r,d,k₀,s,h,y,t,a,q₀⟩,trace,?_,l⟩
  intro I g i
  obtain ⟨u,j⟩ := l _ g i
  have n : namesRows V A f N.carrier K σ := by dsimp [N]; rwa [graph_carrier]
  have v := rows_visible (I := projectedHit V K I) n g (fun _ _ => Iff.rfl)
  obtain ⟨x₀,h₀⟩ := w.full_slice sys.iter M y u
  have b := h₀.real v w.prod w.pick.2.1 x₀ t j h
  have d' : flatDigits V N.carrier Z α := by dsimp [N]; rwa [graph_carrier]
  have eq := d'.match_real g b (fun _ n => h₀.digits_read v w.prod w.pick.2.1 x₀ t r z k₀ n)
  exact eq.symm ▸ b

end IU13B2.Dyadic.InternalTree.Loom
