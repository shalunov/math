import RelayLineBorder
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

theorem flatAfter.unique {P : Prop} (a : V.mem x (C V)) (b : V.mem y (C V))
    (p : flatAfter V V.omega x k P) (q : flatAfter V V.omega y k P)
    (e : MatchesWord V x y k) : x = y := by
  apply same_bits a b
  intro i m
  by_cases t : V.mem i k
  · exact e i t
  exact (p i m t).trans (q i m t).symm

theorem borders.low (b : borders V V.omega x k u v) : flatAfter V V.omega u k False :=
  fun _ t w => iff_false_intro (b.2.2.1 _ t w)

theorem borders.high (b : borders V V.omega x k u v) : flatAfter V V.omega v k True :=
  fun _ t w => iff_true_intro (b.2.2.2 _ t w)

theorem distinguish (a : V.mem x (C V)) (b : V.mem y (C V)) :
    ∃ i, V.mem i V.omega ∧ (MatchesWord V x y i → x = y) := by
  by_cases t : x = y
  · exact ⟨_,V.laws.infinity.1.1,fun _ => t⟩
  have e : ¬∀ i, V.mem i V.omega → (V.mem i x ↔ V.mem i y) := fun p => t (same_bits a b p)
  obtain ⟨i,h⟩ := not_forall.mp e
  have m := Classical.byContradiction (fun n : ¬V.mem i V.omega => h fun r => (n r).elim)
  exact ⟨_,V.laws.infinity.1.2 _ m,fun w => (h fun _ => w _ (end_mem _ _)).elim⟩

def exceptionDepth (V : ZFCModel.{0}) (x k j : V.obj) :=
  V.mem j V.omega ∧ V.sub k j ∧ ∀ y, V.mem y (C V) → MatchesWord V x y j →
    (flatAfter V V.omega y k False ∨ flatAfter V V.omega y k True) → x = y

theorem exceptionDepth.exists (a : V.mem x (C V)) (m : V.mem k V.omega) :
    ∃ j, exceptionDepth V x k j := by
  obtain ⟨u,v,n,o,h⟩ := borders.make V x m
  obtain ⟨i,r,e⟩ := distinguish a n
  obtain ⟨j,s,d⟩ := distinguish a o
  obtain ⟨w,t,l₁,l₂⟩ := InternalTree.larger r s
  obtain ⟨z,p,c,l₃⟩ := InternalTree.larger m t
  refine ⟨z,p,c,?_⟩
  intro y q f g
  rcases g with b|b
  · have eq := flatAfter.unique q n b h.low (bits_trans (bits_symm (InternalTree.shrink f c)) h.1)
    subst y
    exact e (InternalTree.shrink (InternalTree.shrink f l₃) l₁)
  have eq := flatAfter.unique q o b h.high (bits_trans (bits_symm (InternalTree.shrink f c)) h.2.1)
  subst y
  exact d (InternalTree.shrink (InternalTree.shrink f l₃) l₂)

theorem exceptionDepth.close (h : exceptionDepth V x k j) (m : V.mem k V.omega)
    (a : V.mem y (C V)) (e : MatchesWord V x y j) (n : x ≠ y)
    (t : twinBit V V.omega y z) : MatchesWord V x z k := by
  apply bits_trans (InternalTree.shrink e h.2.1)
  rcases t with rfl|p|p
  · exact bits_refl _ _ _
  · by_contra w
    exact n (h.2.2 _ a e (.inr (p.fork m w).1))
  by_contra w
  exact n (h.2.2 _ a e (.inl (p.fork m (fun g => w (bits_symm g))).2))

end IU13B2.Dyadic.InternalTree.Loom
