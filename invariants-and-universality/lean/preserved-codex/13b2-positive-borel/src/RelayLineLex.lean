import RelayLineTail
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

theorem binaryInterval.up (h : binaryInterval V X b) (a : V.mem x (C V))
    (p : bitLess V V.omega x y) : ¬ bitLess V V.omega y (V.app b x) := by
  rcases h.rule _ a with e|d
  · rw [e]
    exact p.asymm
  exact d.no_middle p

theorem binaryInterval.toRight (h : binaryInterval V X b) (a : V.mem x (C V))
    (p : bitLess V V.omega y x) : bitLess V V.omega y (V.app b x) := by
  rcases h.rule _ a with e|d
  · rw [e]
    exact p
  exact p.trans d.lt

theorem binaryInterval.below (h : binaryInterval V X b) (a : V.mem x (C V))
    (p : bitLess V V.omega (V.app b x) y) : bitLess V V.omega x y := by
  rcases h.rule _ a with e|d
  · rwa [← e]
  exact d.lt.trans p

theorem borders.strictLow (p : borders V V.omega x k u v) (a : V.mem x (C V))
    (m : V.mem u (C V)) (q : u ≠ x) : bitLess V V.omega u x := by
  rcases bit_compare m a with d|d|⟨i,t,_,l,r⟩
  · exact (q d).elim
  · exact d
  by_cases g : V.mem i k
  · exact (l ((p.1 _ g).mpr r)).elim
  exact (p.2.2.1 _ t g r).elim

theorem borders.strictHigh (p : borders V V.omega x k u v) (a : V.mem x (C V))
    (m : V.mem v (C V)) (q : v ≠ x) : bitLess V V.omega x v := by
  rcases bit_compare m a with d|⟨i,t,_,l,r⟩|d
  · exact (q d).elim
  · by_cases g : V.mem i k
    · exact (l ((p.2.1 _ g).mp r)).elim
    exact (l (p.2.2.2 _ t g)).elim
  exact d

theorem lineModel.firstCopy (h : lineModel V X b Y) (p : V.mem x Y) :
    ∃ u, V.mem u (C V) ∧ V.app b u = x ∧
      ¬∃ z, V.mem z (C V) ∧ bitNext V V.omega z u := by
  have a := h.1.sub _ (h.sub _ p)
  by_cases t : ∃ z, V.mem z (C V) ∧ bitNext V V.omega z x
  · obtain ⟨u,i,j⟩ := t
    exact ⟨_,i,h.1.next i a j,fun ⟨_,_,e⟩ => e.stop j⟩
  exact ⟨x,a,h.fixed p,t⟩

theorem binaryInterval.finiteFiber (h : binaryInterval V X b) 
    (u₀ : V.mem u (C V)) (e : V.app b u = x)
    (d : ¬∃ z, V.mem z (C V) ∧ bitNext V V.omega z u)
    (t : V.mem y (C V)) (q : V.app b y = x) : y = u ∨ y = x := by
  have i := h.rule _ t
  rw [q] at i
  rcases i with r|r
  · exact .inr r.symm
  have m := h.rule _ u₀
  rw [e] at m
  rcases m with m|m
  · exact (d ⟨_,t,m ▸ r⟩).elim
  exact .inl (r.back m t u₀)

end IU13B2.Dyadic.InternalTree.Loom
