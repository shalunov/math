import WeftGroves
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

theorem gather_nodes (s : classes V N S) (h : V.sub Y S) (c : Count V Y) :
    ∃ A, admissibleNodes V (C V) N V.omega A ∧ ∀ B, V.mem B Y → ∃ α, V.atPair A α B := by
  obtain ⟨R,w⟩ := V.relate Y (V.power N) (push (C V) (push N (V.env V.omega)))
    (fun t => represents V (t 2) (t 3) (t 4) (t 0) (t 1)) (dRep V 5 6 7 0 1)
  change V.Rel Y (V.power N) R (represents V (C V) N V.omega) at w
  obtain ⟨f,m,b⟩ := select w (fun i p => by
    obtain ⟨A,r⟩ := ((s i).mp (h _ p)).2
    exact ⟨A,(V.laws.power_spec _ _).mpr r.1.1,r⟩)
  obtain ⟨A,l,u⟩ := union_small m c fun i p => (b i p).1.2.1
  have z (i) (p : V.mem i Y) : V.sub (V.app f i) A := fun x q => (u _).mpr ⟨i,p,q⟩
  refine ⟨A,⟨?_,l,?_⟩,?_⟩
  · intro x a
    obtain ⟨i,p,q⟩ := (u _).mp a
    exact (b i p).1.1 _ q
  · intro α B r
    obtain ⟨i,p,q⟩ := (u _).mp r
    exact larger_makes ((b i p).1.2.2 _ _ q) (z i p)
  intro i p
  obtain ⟨α,r⟩ := (b i p).2
  exact ⟨α,z i p _ r⟩

def nodeBank (V : ZFCModel.{0}) (N : V.obj) := V.Product V.omegaOne (V.power (C V)) N

theorem in_bank (n : nodeBank V N) (h : V.sub A N) (p : V.atPair A α B) :
    V.mem α V.omegaOne ∧ V.sub B (C V) := by
  obtain ⟨_,_,m,t,k⟩ := (n _).mp (h _ p)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) k
  exact ⟨m,(V.laws.power_spec _ _).mp t⟩

end IU13B2.Dyadic.InternalTree.Loom
