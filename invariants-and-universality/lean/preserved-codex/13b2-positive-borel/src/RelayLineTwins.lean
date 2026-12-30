import RelayLineOrder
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

theorem bitNext.lt (p : bitNext V V.omega x y) : bitLess V V.omega x y := by
  obtain ⟨_,i,h,a,b,_⟩ := p
  exact ⟨_,i,h,a,b⟩

theorem bitNext.no_middle (p : bitNext V V.omega x y)
    (a : bitLess V V.omega x z) (b : bitLess V V.omega z y) : False := by
  obtain ⟨i,m,l,_,_,t⟩ := p
  obtain ⟨j,n,u,h,k⟩ := a
  obtain ⟨r,s,v,c,e⟩ := b
  rcases V.omega_ord.2.2 _ _ n s with rfl|w|w
  · exact c k
  · rcases V.omega_ord.2.2 _ _ n m with rfl|o|o
    · exact (t _ s w).2 e
    · exact h ((l _ o).mpr ((v _ w).mp k))
    exact h (t _ n o).1
  rcases V.omega_ord.2.2 _ _ s m with rfl|o|o
  · exact h (t _ n w).1
  · exact c ((u _ w).mp ((l _ o).mpr e))
  exact (t _ s o).2 e

theorem bitNext.unique (p : bitNext V V.omega x y) (q : bitNext V V.omega x z)
    (a : V.mem y (C V)) (b : V.mem z (C V)) : y = z := by
  rcases bit_compare a b with e|e|e
  · exact e
  · exact (q.no_middle p.lt e).elim
  exact (p.no_middle q.lt e).elim

theorem bitNext.back (p : bitNext V V.omega y x) (q : bitNext V V.omega z x)
    (a : V.mem y (C V)) (b : V.mem z (C V)) : y = z := by
  rcases bit_compare a b with e|e|e
  · exact e
  · exact (p.no_middle e q.lt).elim
  exact (q.no_middle e p.lt).elim

theorem bitNext.stop (p : bitNext V V.omega x y) (q : bitNext V V.omega y z) : False := by
  obtain ⟨i,m,_,_,_,a⟩ := p
  obtain ⟨j,n,_,_,_,b⟩ := q
  obtain ⟨k,e,r,s⟩ := InternalTree.larger (V.laws.infinity.1.2 _ m) (V.laws.infinity.1.2 _ n)
  exact (a _ e (r _ (end_mem _ _))).2 (b _ e (s _ (end_mem _ _))).1

theorem bitNext.eventual (h : bitNext V V.omega x y) :
    Eventual V V.omega x ∧ Eventual V V.omega y := by
  obtain ⟨i,m,_,_,_,s⟩ := h
  have k := V.laws.infinity.1.2 _ m
  have e (j) (n : V.mem j V.omega) (v : ¬V.mem j (V.succ i)) := s j n
    ((V.omega_ord.2.2 _ _ m n).resolve_left
      (fun r => v (r ▸ end_mem _ _)) |>.resolve_right (fun r => v ((V.mem_succ _ _).mpr (.inl r))))
  have l := s _ k (end_mem _ _)
  exact ⟨⟨_,k,fun _ n v => iff_of_true (e _ n v).1 l.1⟩,
    ⟨_,k,fun _ n v => iff_of_false (e _ n v).2 l.2⟩⟩

theorem twinBit.symm (e : twinBit V V.omega x y) : twinBit V V.omega y x :=
  e.elim (fun h => .inl h.symm) (fun h => .inr h.symm)

end IU13B2.Dyadic.InternalTree.Loom
