import RelayLineLex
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

theorem lineModel.lowerPoint (h : lineModel V X b Y) (p : V.mem x Y)
    (a : V.mem u (C V)) (e : V.app b u = x)
    (d : ¬∃ z, V.mem z (C V) ∧ bitNext V V.omega z u) (m : V.mem k V.omega) :
    ∃ l, V.mem l Y ∧ bitLess V V.omega l x ∧
      ∀ z, V.mem z Y → bitLess V V.omega l z → bitLess V V.omega z x → MatchesWord V u z k := by
  have g : V.mem (V.app b u) Y := e.symm ▸ p
  obtain ⟨_,t,r⟩ := h.open_all.2 _ a g
  obtain ⟨j,i,w,v⟩ := InternalTree.larger t m
  obtain ⟨l,_,o,_,s⟩ := borders.make V u i
  have n : l ≠ u := by
    rintro rfl
    exact d (s.low.predecessor a i ((h.inside a).mp g).1)
  have c := s.strictLow a o n
  have f := r _ o (InternalTree.shrink s.1 w)
  have l₀ : bitLess V V.omega (V.app b l) u := by
    rcases bit_compare (h.1.sub _ (h.sub _ f)) a with b'|b'|b'
    · have y := h.1.rule _ o
      rw [b'] at y
      exact (d ⟨_,o,y.resolve_left (Ne.symm n)⟩).elim
    · exact b'
    exact (h.1.up o c b').elim
  refine ⟨_,f,by rw [←e]; exact h.1.toRight a l₀,?_⟩
  intro z q u₀ v₀
  rw [←e] at v₀
  have y := h.1.sub _ (h.sub _ q)
  have z₀ : insideBits V V.omega l u z :=
    ⟨(h.1.below o u₀).asymm,fun u' => h.1.up a u' v₀⟩
  exact InternalTree.shrink (bits_trans s.1 (z₀.prefix o y (bits_symm s.1) i)) v

theorem lineModel.upperPoint (h : lineModel V X b Y) (p : V.mem x Y) (m : V.mem k V.omega) :
    ∃ r, V.mem r Y ∧ bitLess V V.omega x r ∧
      ∀ z, V.mem z Y → bitLess V V.omega x z → bitLess V V.omega z r → MatchesWord V x z k := by
  have a := h.1.sub _ (h.sub _ p)
  have g : V.mem (V.app b x) Y := (h.fixed p).symm ▸ p
  obtain ⟨_,t,q⟩ := h.open_all.2 _ a g
  obtain ⟨j,i,w,v⟩ := InternalTree.larger t m
  obtain ⟨_,r,_,o,s⟩ := borders.make V x i
  have n : r ≠ x := by
    rintro rfl
    exact ((h.1.carrier _).mp (h.sub _ p)).2 (s.high.successor a i ((h.2 _).mp p).2.2)
  refine ⟨_,q _ o (InternalTree.shrink s.2.1 w),h.1.toRight o (s.strictHigh a o n),?_⟩
  intro z u d f
  have z₀ : insideBits V V.omega x r z := ⟨d.asymm,fun t' => h.1.up o t' f⟩
  exact InternalTree.shrink (z₀.prefix a (h.1.sub _ (h.sub _ u)) s.2.1 i) v

def lexBetween (V : ZFCModel.{0}) (l r x : V.obj) :=
  bitLess V V.omega l x ∧ bitLess V V.omega x r

theorem lineModel.bracket (h : lineModel V X b Y) (p : V.mem x Y) (m : V.mem k V.omega) :
    ∃ l r, V.mem l Y ∧ V.mem r Y ∧ lexBetween V l r x ∧
      ∀ z, V.mem z Y → lexBetween V l r z → ∃ u, V.mem u (C V) ∧ V.app b u = x ∧
        MatchesWord V u z k := by
  obtain ⟨u,a,e,d⟩ := h.firstCopy p
  obtain ⟨l,i,j,t⟩ := h.lowerPoint p a e d m
  obtain ⟨r,n,o,s⟩ := h.upperPoint p m
  refine ⟨l,r,i,n,⟨j,o⟩,?_⟩
  have g := h.1.sub _ (h.sub _ p)
  intro z q b'
  rcases bit_compare g (h.1.sub _ (h.sub _ q)) with rfl|v|v
  · exact ⟨_,g,h.fixed p,bits_refl _ _ _⟩
  · exact ⟨_,g,h.fixed p,s _ q v b'.2⟩
  exact ⟨_,a,e,t _ q b'.1 v⟩

end IU13B2.Dyadic.InternalTree.Loom
