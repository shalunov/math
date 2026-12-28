import RelaySupportCover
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

def offsetRows (V : ZFCModel.{0}) (a Ω f : V.obj) :=
  ∀ i y, V.atPair f i y → V.mem i Ω ∧ V.mem y Ω ∧
    (∀ x, V.mem x i → ∃ u, V.atPair f x u) ∧
    (∀ z, V.mem z y ↔ V.mem z a ∨ ∃ x, V.mem x i ∧ V.atPair f x z)

theorem offset_agree (b : offsetRows V a V.omegaTwo f) (c : offsetRows V a V.omegaTwo g)
    (u : V.atPair f i x) (v : V.atPair g i y) : x = y := by
  by_contra n
  obtain ⟨B,r⟩ := V.cut V.omegaTwo (push f (V.env g))
    (fun s => ∃ t z, V.atPair (s 1) (s 0) t ∧ V.atPair (s 2) (s 0) z ∧ t ≠ z) (by int16410)
  change ∀ p, V.mem p B ↔ V.mem p V.omegaTwo ∧ ∃ t z, V.atPair f p t ∧ V.atPair g p z ∧ t ≠ z at r
  have m := (r i).mpr ⟨(b _ _ u).1,x,y,u,v,n⟩
  obtain ⟨p,l,h⟩ := V.laws.foundation B (fun w => V.laws.empty_spec i (w ▸ m))
  obtain ⟨p₀,t,z,j,k,d⟩ := (r _).mp l
  have w (e q r₀) (i : V.mem e p) (a' : V.atPair f e q) (b' : V.atPair g e r₀) : q = r₀ :=
    Classical.byContradiction fun n' => h _ i ((r _).mpr
      ⟨V.laws.omegaTwo_spec.1.1.1 _ p₀ _ i,_,_,a',b',n'⟩)
  apply d
  apply V.laws.ext
  intro e
  rw [(b _ _ j).2.2.2,(c _ _ k).2.2.2]
  refine or_congr Iff.rfl (exists_congr fun u => and_congr_right fun t => ?_)
  constructor
  · intro x'
    obtain ⟨q,a'⟩ := (c _ _ k).2.2.1 _ t
    exact (w _ _ _ t x' a').symm ▸ a'
  intro y'
  obtain ⟨q,a'⟩ := (b _ _ j).2.2.1 _ t
  exact w _ _ _ t a' y' ▸ a'

end IU13B2.Dyadic.InternalTree.Loom
