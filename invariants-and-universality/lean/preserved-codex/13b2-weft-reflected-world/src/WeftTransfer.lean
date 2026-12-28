import WeftSupply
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

theorem silver_at_onto (j : Inclusion V E) (t : Function.Surjective j.j)
    (f : SilverLanguage.Formula (Fin 2)) (x w : V.obj) :
    silverAt V f x w ↔ silverAt E f (j.j x) (j.j w) := by
  rw [←silver_binary,←silver_binary,onto_holds j t]
  have eq : j.j ∘ push x (V.env w) = push (j.j x) (E.env (j.j w)) := by
    funext i
    cases i <;> rfl
  rw [eq]

theorem dense_supplies [Countable V.obj] (o : OrderOn V P L) (d : DenseOn V P L X)
    (M : Presentation (internalOrder o))
    (N : Presentation (internalOrder (restricted_order o d)))
    (f : SilverLanguage.Formula (Fin 2)) :
    supplies V (silverReversed f) N.carrier N.edges ↔
      supplies V (silverReversed f) M.carrier M.edges := by
  rw [supplies_iff N f,supplies_iff M f]
  constructor
  · intro a G g
    have h := (dense_segment o d g).1
    exact (silver_same (same_extension o d M g N h) _).mp (a h)
  intro a I h
  obtain ⟨g,k⟩ := dense_up o d h
  have r : SameExtension N h M g := by
    have b (J : Set V.obj) (eq : segment V (Up V P L I) X = J)
        (v : Generic (internalOrder (restricted_order o d)) J) : SameExtension N v M g := by
      subst J
      exact same_extension o d M g N v
    exact b _ k h
  exact (silver_same r _).mpr (a g)

theorem missing_parameter (M : Presentation O) (f : SilverLanguage.Formula (Fin 2))
    (h : ¬ supplies V (silverReversed f) M.carrier M.edges) :
    ∃ x p, O.valid p ∧ (∀ w, ¬ canOffer V (silverReversed f) M.edges x p w) ∧
      ∀ {G : Set V.obj}, ∀ g : Generic O G, p ∈ G →
        ∀ a, ¬ silverAt (extension M g) f (g.name x) a := by
  unfold supplies at h
  obtain ⟨x,k⟩ := not_forall.mp h
  obtain ⟨p,m⟩ := not_forall.mp k
  obtain ⟨i,n⟩ := Classical.not_imp.mp m
  refine ⟨x,p,(M.valid _).mp i,fun w t => n ⟨w,t⟩,?_⟩
  intro G g b y j
  obtain ⟨w,rfl⟩ := as_name g y
  obtain ⟨q,a,t⟩ := (silver_reversed M g f x w).mp j
  obtain ⟨z,_,l,k⟩ := g.directed _ b _ a
  exact n ⟨w,z,(M.edge _ _).mpr l,offer_mono (M := M) t k⟩

end IU13B2.Dyadic.InternalTree.Loom
