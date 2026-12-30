import RelayLineTwins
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

def properExpansion (V : ZFCModel.{0}) (o c x : V.obj) :=
  ¬∃ y, V.mem y c ∧ bitNext V o x y

structure binaryInterval (V : ZFCModel.{0}) (I b : V.obj) : Prop where
  carrier : ∀ x, V.mem x I ↔ V.mem x (C V) ∧ properExpansion V V.omega (C V) x
  map : V.Map b (C V) I
  rule : ∀ x, V.mem x (C V) → V.app b x = x ∨ bitNext V V.omega x (V.app b x)

theorem binaryInterval.exists (V : ZFCModel.{0}) : ∃ I b, binaryInterval V I b := by
  obtain ⟨I,h⟩ := V.cut (C V) (push V.omega (V.env (C V)))
    (fun s => properExpansion V (s 1) (s 2) (s 0))
    (by unfold properExpansion bitNext MatchesWord; int16410)
  change ∀ x, V.mem x I ↔ V.mem x (C V) ∧ properExpansion V V.omega (C V) x at h
  obtain ⟨_,r⟩ := V.relate (C V) I (V.env V.omega)
    (fun s => s 1 = s 0 ∨ bitNext V (s 2) (s 0) (s 1)) (by unfold bitNext MatchesWord; int16410)
  change V.Rel (C V) I _ (fun x y => y = x ∨ bitNext V V.omega x y) at r
  obtain ⟨b,m,k⟩ := select r (by
    intro x a
    by_cases z : ∃ y, V.mem y (C V) ∧ bitNext V V.omega x y
    · obtain ⟨y,c,d⟩ := z
      exact ⟨y,(h y).mpr ⟨c,fun ⟨_,_,e⟩ => d.stop e⟩,.inr d⟩
    exact ⟨x,(h x).mpr ⟨a,z⟩,.inl rfl⟩)
  exact ⟨I,b,h,m,k⟩

theorem binaryInterval.sub (h : binaryInterval V X b) : V.sub X (C V) :=
  fun _ i => ((h.carrier _).mp i).1

theorem binaryInterval.fixed (h : binaryInterval V X b) (m : V.mem x X) : V.app b x = x :=
  (h.rule _ (h.sub _ m)).resolve_right fun k => ((h.carrier _).mp m).2
    ⟨_,h.sub _ (h.map.2 _ (h.sub _ m)).1,k⟩

theorem binaryInterval.next (h : binaryInterval V X b) (m : V.mem x (C V))
    (n : V.mem y (C V)) (k : bitNext V V.omega x y) : V.app b x = y := by
  have t := h.map.2 _ m
  rcases h.rule _ m with w|w
  · exact (((h.carrier _).mp (w ▸ t.1)).2 ⟨_,n,k⟩).elim
  exact w.unique k (h.sub _ t.1) n

theorem binaryInterval.fiber (h : binaryInterval V X b) (m : V.mem x (C V)) (n : V.mem y (C V)) :
    V.app b x = V.app b y ↔ twinBit V V.omega x y := by
  constructor
  · intro r
    have u := h.rule _ m
    rw [r] at u
    rcases u with e|e <;> rcases h.rule _ n with k|k
    · exact .inl (e.symm.trans k)
    · exact .inr (.inr (e ▸ k))
    · exact .inr (.inl (k ▸ e))
    exact .inl (e.back k m n)
  rintro (rfl|k|k)
  · rfl
  · have e := h.next m n k
    exact e.trans (h.fixed (e ▸ (h.map.2 _ m).1)).symm
  have e := h.next n m k
  exact (h.fixed (e ▸ (h.map.2 _ n).1)).trans e.symm

end IU13B2.Dyadic.InternalTree.Loom
