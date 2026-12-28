import WeftResolver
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

open SyntaxAll
variable {O : IU11121.Forcing.Order V.toSets} {M : Presentation O}
variable {φ : Formula}

/-- The selector itself is a ground set, uniform over a whole internal set
of names. The choice is independent of the eventual generic. -/
theorem resolver_graph [Countable V.obj] (M : Presentation O)
    (f : SilverLanguage.Formula (Fin 2)) (A : V.obj) :
    ∃ B F, V.Map F A B ∧
      ∀ x, V.mem x A → resolver V (silverReversed f) M.carrier M.edges x (V.app F x) := by
  let φ := silverReversed f
  let rel : GroundRelation V := fun s x N => resolver V φ (s 0) (s 1) x N
  have d : InternallyCodedRelation V rel := fun ι i j => dResolver V φ (ι 0) (ι 1) i j
  obtain ⟨B,h⟩ := ground_internal_witness_bound (ground_transitive_cover V) d
    (push M.carrier (V.env M.edges)) A
  obtain ⟨R,r⟩ := V.relate A B (push M.carrier (V.env M.edges))
    (fun s => resolver V φ (s 2) (s 3) (s 0) (s 1)) (dResolver V φ 5 6 0 1)
  change V.Rel A B R (resolver V φ M.carrier M.edges) at r
  obtain ⟨F,t,k⟩ := select r (fun x b => h x b (resolver_exists M f x))
  exact ⟨B,F,t,k⟩

theorem uniform_names [Countable V.obj] (M : Presentation O)
    (f : SilverLanguage.Formula (Fin 2)) (A : V.obj) :
    ∃ B F, V.Map F A B ∧
      ∀ x, V.mem x A → (∀ i, V.mem i (V.app F x) → ∃ b p, i = V.ordered b p) ∧
        ∀ {G : Set V.obj}, ∀ g : Generic O G,
          (∃ y, silverAt (extension M g) f (g.name x) y) ↔
            silverAt (extension M g) f (g.name x) (g.name (V.app F x)) := by
  obtain ⟨B,F,t,k⟩ := resolver_graph M f A
  exact ⟨B,F,t,fun x i => ⟨(k x i).1,fun {_} g => resolver_value M g f (k x i)⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
