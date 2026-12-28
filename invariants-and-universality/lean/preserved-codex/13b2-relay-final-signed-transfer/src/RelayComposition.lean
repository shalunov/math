import RelaySplit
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

def joinGraph : Formula :=
  ex (ex (ex (both (IU11121.Forcing.Syntax.ordered 2 1 3)
    (both (entry 4 2 0) (entry 5 0 1)))))

def compPoint (V : ZFCModel.{0}) (f g z : V.obj) :=
  ∃ x y b, z = V.ordered x y ∧ V.atPair f x b ∧ V.atPair g b y

theorem join_point (h : V.isTrans H) (p : V.mem f H) (q : V.mem g H) (m : V.mem z H) :
    Sat V H (push z (push f (V.env g))) joinGraph ↔ compPoint V f g z := by
  let r := push z (push f (V.env g))
  have law (x y b) (i : V.mem x H) (j : V.mem y H) (k : V.mem b H) :
      Sat V H (push b (push y (push x r)))
        (both (IU11121.Forcing.Syntax.ordered 2 1 3) (both (entry 4 2 0) (entry 5 0 1))) ↔
      z = V.ordered x y ∧ V.atPair f x b ∧ V.atPair g b y := by
    rw [inside_both,inside_both,inside_ordered h _ 2 1 3 i j m,
      inside_entry h _ 4 2 0 p i k,inside_entry h _ 5 0 1 q k j]
    rfl
  rw [joinGraph,inside_ex]
  constructor
  · rintro ⟨x,i,w⟩
    obtain ⟨y,j,t⟩ := (inside_ex _ _ _ _).mp w
    obtain ⟨b,k,u⟩ := (inside_ex _ _ _ _).mp t
    exact ⟨x,y,b,(law _ _ _ i j k).mp u⟩
  rintro ⟨x,y,b,l,u,v⟩
  obtain ⟨i,k⟩ := Fragment.components h (h _ p _ u)
  have j := (Fragment.components h (h _ q _ v)).2
  exact ⟨x,i,(inside_ex _ _ _ _).mpr ⟨y,j,(inside_ex _ _ _ _).mpr
    ⟨b,k,(law _ _ _ i j k).mpr ⟨l,u,v⟩⟩⟩⟩

theorem comp_closed (h : SetAlgebra V H) (s : admitsCut V H joinGraph)
    (p : V.mem f H) (q : V.mem g H) (m : V.Map f A B) (n : V.Map g B T) :
    ∃ w, V.mem w H ∧ V.Map w A T ∧ ∀ t, V.mem t A → V.app w t = V.app g (V.app f t) := by
  obtain ⟨C',c,r⟩ := h.product (h.join (h.join p)) (h.join (h.join q))
  obtain ⟨w,k,e⟩ := s C' c (push f (V.env g)) (by rintro (_|i); exact p; exact q)
  have row (t) (i : V.mem t A) : V.atPair w t (V.app g (V.app f t)) := by
    have a := m.2 t i
    have b := n.2 _ a.1
    have d := (product_entry r _ _).mpr ⟨BinaryNames.childBound_has a.2,second_bound b.2⟩
    exact (e _).mpr ⟨d,(join_point h.trans p q (h.trans _ c _ d)).mpr ⟨_,_,_,rfl,a.2,b.2⟩⟩
  have graph {z} (j : V.mem z w) : ∃ x, V.mem x A ∧ z = V.ordered x (V.app g (V.app f x)) := by
    obtain ⟨x,y,b,rfl,u,v⟩ := (join_point h.trans p q (h.trans _ k _ j)).mp ((e _).mp j).2
    obtain ⟨t,i,l⟩ := m.1 _ u
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) l
    exact ⟨_,i,congrArg (V.ordered _) (map_at n v).symm⟩
  have eq (t) (i : V.mem t A) := V.laws.application _ _ _ (row _ i) (by
    intro y j
    obtain ⟨_,_,l⟩ := graph j
    obtain ⟨rfl,e⟩ := ordered_inj (M := V) l
    exact e)
  refine ⟨_,k,⟨?_,?_⟩,eq⟩
  · intro z j
    obtain ⟨t,i,e⟩ := graph j
    exact ⟨_,i,by rw [e,eq _ i]⟩
  intro x i
  rw [eq _ i]
  exact ⟨(n.2 _ (m.2 _ i).1).1,row _ i⟩

end IU13B2.Dyadic.InternalTree.Loom
