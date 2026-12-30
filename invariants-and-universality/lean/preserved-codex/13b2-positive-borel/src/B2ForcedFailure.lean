import B2PullNames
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

variable {O' : IU11121.Forcing.Order (extension M g).toSets}
variable {S' : Set (extension M g).obj} {N' : Presentation O'} {h' : Generic O' S'}
variable {J : V.obj → Prop}

def badWitness (V : ZFCModel.{0}) (θ : SilverLanguage.Formula (Fin 2)) (X : V.obj) :=
  (∃ a Y R γ f A U v L, Marked V a Y R γ f A U v X ∧
    sharpLiteralConstructible V A X ∧ forcingTail V (sharpLiteralConstructible V A)
      L (fun z => z = A) γ) ∧ ∀ y, ¬silverAt V θ X y

def missingGround (V : ZFCModel.{0}) (θ : SilverLanguage.Formula (Fin 2)) :=
  ∃ D b w, V.Ordinal b ∧ V.sub D b ∧ silverAt V θ D w ∧ ∀ J, ¬groundGood V D J

theorem newWitnessOrFailure (M : Presentation O) (g : Generic O S)
    {Ω : IU11121.Forcing.Order (extension M g).toSets} {G : Set (extension M g).obj}
    (N : Presentation Ω) (h : Generic Ω G) (θ : SilverLanguage.Formula (Fin 2))
    (s : silverHolds V (silverEvery θ)) :
    missingGround V θ ∨ silverHolds (extension N h) (silverEvery θ) ∨
      ∃ X D b w J, V.Ordinal b ∧ V.sub D b ∧ silverAt V θ D w ∧
        stackedMark M g N h D b J X ∧ badWitness (extension N h) θ X := by
  by_cases t : missingGround V θ
  · exact .inl t
  right
  by_cases y : silverHolds (extension N h) (silverEvery θ)
  · exact .inl y
  right
  by_contra n
  apply y
  apply (silver_every _ _).mpr
  intro x
  obtain ⟨D,b,o,a,r⟩ := pull_parameter M g N h x
  obtain ⟨w,v⟩ := (silver_every _ _).mp s D
  by_contra z
  exact t ⟨D,b,w,o,a,v,fun J j =>
    n ⟨x,D,b,w,J,o,a,v,r J j,(r J j).newParameter,fun u k => z ⟨u,k⟩⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
