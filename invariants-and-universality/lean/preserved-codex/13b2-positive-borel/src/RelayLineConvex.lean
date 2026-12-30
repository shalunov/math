import RelayLineStrip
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

def insideBits (V : ZFCModel.{0}) (o x y z : V.obj) :=
  ¬bitLess V o z x ∧ ¬bitLess V o y z

theorem bit_chain (a : V.mem x (C V)) (b : V.mem y (C V))
    (p : ¬bitLess V V.omega y x) (q : ¬bitLess V V.omega z y) :
    ¬bitLess V V.omega z x := by
  rcases bit_compare a b with rfl|e|e
  · exact q
  · exact fun h => q (h.trans e)
  exact (p e).elim

theorem insideBits.prefix (a : V.mem x (C V)) (c : V.mem z (C V))
    (h : insideBits V V.omega x y z) (e : MatchesWord V x y k) (m : V.mem k V.omega) :
    MatchesWord V x z k := by
  rcases bit_compare a c with rfl|⟨i,n,w,p,q⟩|v
  · exact bits_refl _ _ _
  · rcases V.omega_ord.2.2 _ _ n m with rfl|j|j
    · exact w
    · exact (h.2 ⟨i,n,bits_trans (bits_symm (InternalTree.shrink e (InternalTree.left m j))) w,
        mt (e _ j).mpr p,q⟩).elim
    exact InternalTree.shrink w (InternalTree.left n j)
  exact (h.1 v).elim

theorem bitNext.inside (h : bitNext V V.omega x y) (e : insideBits V V.omega x y z)
    (a : V.mem x (C V)) (b : V.mem y (C V)) (c : V.mem z (C V)) : x = z ∨ y = z := by
  rcases bit_compare a c with rfl|p|p
  · exact .inl rfl
  · rcases bit_compare b c with rfl|q|q
    · exact .inr rfl
    · exact (e.2 q).elim
    exact (h.no_middle p q).elim
  exact (e.1 p).elim

def clampBits (V : ZFCModel.{0}) (o a b t z : V.obj) :=
  (bitLess V o t a ∧ z = a) ∨ (bitLess V o b t ∧ z = b) ∨
    (insideBits V o a b t ∧ z = t)

theorem clampBits.exists (V : ZFCModel.{0}) {a b t : V.obj} (p : V.mem a (C V))
    (q : V.mem b (C V)) (r : V.mem t (C V)) :
    ∃ z, V.mem z (C V) ∧ clampBits V V.omega a b t z := by
  by_cases h : bitLess V V.omega t a
  · exact ⟨_,p,.inl ⟨h,rfl⟩⟩
  by_cases w : bitLess V V.omega b t
  · exact ⟨_,q,.inr (.inl ⟨w,rfl⟩)⟩
  exact ⟨_,r,.inr (.inr ⟨⟨h,w⟩,rfl⟩)⟩

theorem clampBits.inside (h : clampBits V V.omega a b t z) (d : ¬bitLess V V.omega b a) :
    insideBits V V.omega a b z := by
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨p,rfl⟩
  · exact ⟨bitLess.irrefl,d⟩
  · exact ⟨d,bitLess.irrefl⟩
  exact p

theorem clampBits.left (h : clampBits V V.omega a b V.empty z) (p : V.mem a (C V)) :
    z = a := by
  rcases h with ⟨_,rfl⟩|⟨⟨i,_,_,_,q⟩,_⟩|⟨w,rfl⟩
  · rfl
  · exact (V.laws.empty_spec i q).elim
  rcases bit_compare (digit_is_real V.laws.infinity.1.1) p with r|r|⟨i,_,_,_,q⟩
  · exact r
  · exact (w.1 r).elim
  exact (V.laws.empty_spec i q).elim

theorem clampBits.right (h : clampBits V V.omega a b V.omega z) (p : V.mem b (C V)) :
    z = b := by
  rcases h with ⟨⟨_,m,_,q,_⟩,_⟩|⟨_,rfl⟩|⟨w,rfl⟩
  · exact (q m).elim
  · rfl
  rcases bit_compare ((V.laws.power_spec _ _).mpr (refl V.omega)) p with r|⟨_,m,_,q,_⟩|r
  · exact r
  · exact (q m).elim
  exact (w.2 r).elim

end IU13B2.Dyadic.InternalTree.Loom
