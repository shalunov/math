import B2PreparedWins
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

variable {θ : SilverLanguage.Formula (Fin 2)} {p : V.obj}

/-- An actual value, at its original parameter name, yields a stronger
condition in the very same generic and an actual witness name there. -/
theorem offer_at_value (M : Presentation O) (g : Generic O S)
    (i : p ∈ S) (x : V.obj) (u : (extension M g).obj) :
    silverAt (extension M g) θ (g.name x) u ↔
      ∃ w q, g.name w = u ∧ q ∈ S ∧ V.atPair M.edges q p ∧
        offers V (silverReversed θ) M.edges x q w := by
  constructor
  · intro l
    obtain ⟨w,rfl⟩ := as_name g u
    obtain ⟨a,j,b⟩ := (silver_reversed M g θ x w).mp l
    obtain ⟨q,d,t,r⟩ := g.directed _ i _ j
    exact ⟨w,q,rfl,d,(M.edge _ _).mpr t,offer_mono (M := M) b r⟩
  rintro ⟨w,q,rfl,j,_,n⟩
  exact (silver_reversed M g θ x w).mpr ⟨q,j,n⟩

def nameTest (M : Presentation O) (θ : SilverLanguage.Formula (Fin 2)) (p x : V.obj) :=
  ∃ S, ∃ g : Generic O S, p ∈ S ∧
    let E := extension M g
    ∃ α X R β f B T u J,
      Marked E α X R β f B T u (g.name x) ∧ sharpLiteralConstructible E B (g.name x) ∧
      forcingTail E (sharpLiteralConstructible E B) J (fun z => z = B) β ∧
      ∀ y, ¬silverAt E θ (g.name x) y

theorem declined_name_test [Countable V.obj] (h : allLiteralTails V)
    (M : Presentation O) (h₀ : V.mem p M.carrier)
    (n : ¬∃ w, canOffer V (silverReversed θ) M.edges x p w) : nameTest M θ p x := by
  obtain ⟨S,g,i⟩ := generate O ((M.valid p).mp h₀)
  obtain ⟨α,X,R,β,f,B,T,u,J,m,r,l⟩ := (h.push M g).everySet (g.name x)
  refine ⟨S,g,i,α,X,R,β,f,B,T,u,J,m,r,l,?_⟩
  intro y k
  obtain ⟨w,q,_,_,v,b⟩ := (offer_at_value M g i x y).mp k
  exact n ⟨w,q,v,b⟩

end IU13B2.Dyadic.InternalTree.Loom
