import Directed.UniformNeg
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

variable {h₀ p₀ a₀ b₀ c₀ : N M}

open RR.Internal.Cubical
open FirstJump.Scalar.Internal (NonDyadic random_nondyadic rankPC)

open LeastPredecessor.Internal
open _root_.Edge FirstJump.Minima.Internal
open Design

variable {prime : Fn M}

/-- Choose all programs before fixing any base, random tape or root. -/
theorem construct (p : Inside prime) (c : Cyclic g prime) (m : ∀ r, hi r ≤ 1 → Moves g r) :
    ∃ d : Design M, d.prime = prime ∧ Implementation g d := by
  obtain ⟨bits,unroll,u⟩ := fixed_conversion g
  obtain ⟨main,b⟩ := fixed_mult g
  obtain ⟨sampler,h,f⟩ := fixed_neg g p bits
  let d := Design.mk prime sampler main unroll bits
  have z : Programs g d := by
    constructor
    · exact fun B r x a t _ _ => b B r x a t
    exact fun R r e k _ => f R r e.1 e.2.2.1 k
  exact ⟨d,rfl,p,h,c,m,z,fun X Z r => (u X Z r).1,fun X Z r => (u X Z r).2⟩

theorem record_machine (ad : AD M) (p : Inside prime) (c : Cyclic g prime)
    (m : ∀ r, hi r ≤ 1 → Moves g r) :
    ∃ d : Design M, d.prime = prime ∧ Implementation g d ∧
      (∀ P, _root_.Edge.samplers d P) ∧
      (∀ P R B, MartinLof P R → d.Alphabet B R ∧ FairSides d B R) ∧
      (∀ x, Inside x → Range g x → ∀ B i j,
        nonsingular (fun R => Program.readout (nextName g B x i j R) d.unroll)) ∧
      ∀ J P C B R O, DegreeMap J → High J P C → TLe C B → Root J P B R →
        StableLabel J B → TLe B O → StableLabel J O → J O = J B →
        (AE (fun Z => ∀ i j, let s := d.seed B R Z
          Inverse.glb (leftAt s i) (d.rightAt s j) B)) ∧
        (AE (RecordsAt d J P C B O R) ∨ ∃ i j, obstruction d O B P i j) := by
  obtain ⟨d,h,a⟩ := construct p c m
  exact ⟨d,h,a,a.samplersAt,fun _ _ B r => a.channel ad r B,
    fun _ l t => a.opposite_fair ad l t,
    fun _ _ _ _ _ _ u k b q w j o e =>
      ⟨meets ad u k b q w a,records ad u k b q w j o e a⟩⟩

end Product

end Directed
