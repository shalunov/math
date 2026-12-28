import WeftBound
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

open FirstOrder
variable {α : Type} {O : IU11121.Forcing.Order V.toSets}

theorem silver_realize (f : SilverLanguage.Formula α) (a : α → Nat)
    (u : α → V.obj) (s : Nat → V.obj) (h : ∀ i, s (a i) = u i) :
    (silverCode f a Fin.elim0).holds V.mem s ↔
      @Language.Formula.Realize SilverLanguage V.obj (silverStructure V) α f u :=
  silver_eval f a Fin.elim0 u default s h (fun i => Fin.elim0 i)

theorem silver_iff (φ : SilverLanguage.Sentence) (s : Nat → V.obj) :
    (silverSentence φ).holds V.mem s ↔ silverHolds V φ :=
  silver_realize φ Empty.elim default s (fun i => nomatch i)

theorem silver_hull (V : ZFCModel.{0}) (φ : SilverLanguage.Sentence) :
    silverHolds (Cross.hull V) φ ↔ silverHolds V φ := by
  let s : Nat → (Cross.hull V).obj := fun _ => (Cross.hull V).omega
  exact (silver_iff φ s).symm.trans (((Cross.hullMap V).elementary _ s).trans (silver_iff φ _))

theorem silver_onto (j : Inclusion V E) (t : Function.Surjective j.j)
    (φ : SilverLanguage.Sentence) : silverHolds V φ ↔ silverHolds E φ :=
  (silver_iff φ (fun _ => V.omega)).symm.trans ((onto_holds j t _ _).trans (silver_iff φ _))

theorem silver_truth (M : Presentation O) (g : Generic O G) (φ : SilverLanguage.Sentence)
    (s : Nat → V.obj) :
    silverHolds (extension M g) φ ↔ Seen G (Forces O s (silverSentence φ)) :=
  (silver_iff (V := extension M g) φ (fun i => g.name (s i))).symm.trans (g.truth s _)

theorem silver_same {O' : IU11121.Forcing.Order V.toSets} {G' : Set V.obj}
    {N : Presentation O'} {h : Generic O' G'} {M : Presentation O} {g : Generic O G}
    (z : SameExtension N h M g) (φ : SilverLanguage.Sentence) :
    silverHolds (extension N h) φ ↔ silverHolds (extension M g) φ := by
  obtain ⟨j,t,_⟩ := z
  exact silver_onto j t φ

end IU13B2.Dyadic.InternalTree.Loom
