import RelayRadarBoth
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

def recorded (V : ZFCModel.{0}) (X B f a p : V.obj) :=
  ∃ F, V.sub F X ∧ followsTo V X B f F a ∧ V.mem p F

theorem recorded_fo (X B f a p : Nat) :
    Uniform (fun V s => recorded V (s X) (s B) (s f) (s a) (s p)) := by
  unfold recorded
  repeat first | apply followsTo_fo | apply exF | apply subF | apply con | apply memF

theorem recorded_iff (d : V.Ordinal a) (u : V.sub F X) (h : followsTo V X B f F a)
    (m : early V p a) :
    recorded V X B f a p ↔ V.mem p F := by
  refine ⟨?_,fun i => ⟨F,u,h,i⟩⟩
  rintro ⟨H,s,z,k⟩
  exact (z.unique d s u h p m).mp k

def recoverAt (M : Presentation O) (M' : Presentation O') (f a : V.obj)
    {I : Set V.obj} (b : Generic O' I) : Set V.obj :=
  {p | V.mem p M.carrier ∧
    let e := checkInclusion M' b
    recorded (extension M' b) (e.j M.carrier) (filterObj M' b) (e.j f) (e.j a) (e.j p)}

def responseRow (V : ZFCModel.{0}) (θ : Formula) (X B f a N L p q : V.obj) :=
  ∃ v, Checked V N p v ∧ Interpret V L (push X (push B (push f (push a (V.env v))))) θ q

theorem dResponseRow (V : ZFCModel.{0}) (θ : Formula) (X B f a N L p q : Nat) :
    V.D (fun s => responseRow V θ (s X) (s B) (s f) (s a) (s N) (s L) (s p) (s q)) := by
  unfold responseRow
  apply D.some
  apply D.both (dChecked V (N+1) (p+1) 0)
  refine (dInterpret V θ (L+1) (q+1)
    (fun n => match n with | 0 => X+1 | 1 => B+1 | 2 => f+1 | 3 => a+1 | _ => 0)).congr ?_
  intro s
  have z : (fun i => s (match i with | 0 => X+1 | 1 => B+1 | 2 => f+1 | 3 => a+1 | _ => 0)) =
      push (s (X+1)) (push (s (B+1)) (push (s (f+1)) (push (s (a+1)) (V.env (s 0))))) := by
    funext i
    rcases i with _|_|_|_|i <;> rfl
  rw [z]

end IU13B2.Dyadic.InternalTree.Loom
