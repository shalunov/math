import B2WitnessName
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {θ : SilverLanguage.Formula (Fin 2)}

/-- Interface for the marked-code validator. The output is for x, even
when x is new and distinct from the bounded ordinal code B. -/
def validateMarked (V : ZFCModel.{0}) (θ : SilverLanguage.Formula (Fin 2)) :=
  ∀ x α X R β f B T u J, Marked V α X R β f B T u x →
    sharpLiteralConstructible V B x →
    forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β →
    ∃ y, silverAt V θ x y

theorem validateMarked.read (l : validateMarked V θ) (h : allLiteralTails V) :
    silverHolds V (silverEvery θ) := by
  apply (silver_every V θ).mpr
  intro x
  obtain ⟨α,X,R,β,f,B,T,u,J,m,r,n⟩ := h.everySet x
  exact l x α X R β f B T u J m r n

theorem validateMarked.excludes (M : Presentation O) {p : V.obj}
    (l : ∀ {S : Set V.obj}, ∀ g : Generic O S, p ∈ S → validateMarked (extension M g) θ)
    (n : nameTest M θ p x) : False := by
  obtain ⟨_,g,i,α,X,R,β,f,B,T,u,J,m,r,b,c⟩ := n
  obtain ⟨y,q⟩ := l g i _ α X R β f B T u J m r b
  exact c y q

theorem validateMarked.supply [Countable V.obj] (M : Presentation O)
    (h : allLiteralTails V)
    (l : ∀ {S : Set V.obj}, ∀ g : Generic O S, validateMarked (extension M g) θ) :
    supplies V (silverReversed θ) M.carrier M.edges := by
  intro x p m
  exact Classical.byContradiction fun n =>
    validateMarked.excludes M (fun g _ => l g) (declined_name_test h M m n)

end IU13B2.Dyadic.InternalTree.Loom
