import B2GroundRestriction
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

/-- No parameter coding by an external real. The second argument is
the actual supplied witness for the bounded ordinal mark B itself. -/
def witnessesToTails (V : ZFCModel.{0}) (θ : SilverLanguage.Formula (Fin 2)) :=
  ∀ B b, V.Ordinal b → V.sub B b → ∀ w, silverAt V θ B w → ∃ J, groundGood V B J

theorem witnessesToTails.obtainAll (p : witnessesToTails V θ)
    (h : silverHolds V (silverEvery θ)) : hasMarkedTails V := by
  intro B b o m
  obtain ⟨w,v⟩ := (silver_every _ _).mp h B
  exact p B b o m w v

theorem allLiteralTails.name_criterion [Countable V.obj] (h : allLiteralTails V)
    (M : Presentation O) :
    supplies V (silverReversed θ) M.carrier M.edges ↔
      ∀ {S : Set V.obj}, ∀ g : Generic O S, validateMarked (extension M g) θ := by
  refine ⟨?_,validateMarked.supply M h⟩
  intro S₀ S g x _ _ _ _ _ _ _ _ _ _ _ _
  exact (silver_every _ _).mp (supplies_at M g θ S₀) x

theorem witnessesToTails.atForcing [Countable V.obj] (p : witnessesToTails V θ)
    (h : silverHolds V (silverEvery θ)) (M : Presentation O) :
    supplies V (silverReversed θ) M.carrier M.edges ↔
      ∀ {S : Set V.obj}, ∀ g : Generic O S, validateMarked (extension M g) θ :=
  (p.obtainAll h).ground.name_criterion M

end IU13B2.Dyadic.InternalTree.Loom
