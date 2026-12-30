import RelayLineBand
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

theorem bit_cutoff (m : V.mem k V.omega) (n : V.mem i V.omega) (p : ¬V.mem i k) :
    V.sub k i := by
  rcases V.omega_ord.2.2 _ _ m n with rfl|q|q
  · exact refl _
  · exact InternalTree.left n q
  exact (p q).elim

structure innerBounds (V : ZFCModel.{0}) (k a b : V.obj) : Prop where
  first : V.mem a (C V)
  last : V.mem b (C V)
  low : V.mem k a
  high : ¬ V.mem k b
  bounds : ∀ x, mixedAt V V.omega V.empty k x → insideBits V V.omega a b x

theorem innerBounds.exists (m : V.mem k V.omega) : ∃ a b, innerBounds V k a b := by
  obtain ⟨_,a,_,i,p⟩ := borders.make V V.empty m
  obtain ⟨b,_,j,_,q⟩ := borders.make V V.omega m
  refine ⟨a,b,i,j,p.2.2.2 _ m (fun e => not_self e),q.2.2.1 _ m (fun e => not_self e),?_⟩
  intro x t
  constructor
  · rintro ⟨n,u,v,_,w⟩
    have l : V.sub k n := bit_cutoff m u (fun r => V.laws.empty_spec _ ((p.2.1 _ r).mpr w))
    exact t.1 (bits_trans p.2.1 (bits_symm (InternalTree.shrink v l)))
  rintro ⟨n,u,v,w,_⟩
  have l : V.sub k n := bit_cutoff m u (fun r => w ((q.1 _ r).mp u))
  exact t.2 (bits_trans q.1 (InternalTree.shrink v l))

theorem innerBounds.ordered (h : innerBounds V k a b) (p : V.mem x (C V))
    (q : mixedAt V V.omega V.empty k x) : ¬ bitLess V V.omega b a :=
  bit_chain h.first p (h.bounds _ q).1 (h.bounds _ q).2

theorem innerBounds.interior (h : innerBounds V k a b) (m : V.mem k V.omega)
    (p : insideBits V V.omega a b x) : x ≠ V.empty ∧ x ≠ V.omega := by
  constructor
  · rintro rfl
    rcases bit_compare (lineEmpty V) h.first with e|e|⟨_,_,_,_,g⟩
    · exact V.laws.empty_spec _ (e.symm ▸ h.low)
    · exact p.1 e
    exact V.laws.empty_spec _ g
  rintro rfl
  rcases bit_compare h.last (lineFull V) with e|e|⟨_,w,_,z,_⟩
  · exact h.high (e.symm ▸ m)
  · exact p.2 e
  exact z w

theorem clampBits.fixed (h : clampBits V V.omega a b t x)
    (q : insideBits V V.omega a b t) : x = t := by
  rcases h with c|c|c
  · exact (q.1 c.1).elim
  · exact (q.2 c.1).elim
  exact c.2

end IU13B2.Dyadic.InternalTree.Loom
