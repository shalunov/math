import RelaySelection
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

def pullLocal (V : ZFCModel.{0}) (A f : V.obj) (I : Set V.obj) : Set V.obj :=
  {p | V.mem p A ∧ V.app f p ∈ I}

theorem pulled_filter (w : Collapse V H A U f forms)
    (g : LocalFilter V (V.app f Q) (V.app f L) U I) :
    ownFilter V A f (pullLocal V A f I) = I := by
  ext x
  constructor
  · rintro ⟨p,_,⟨_,m⟩,rfl⟩
    exact m
  intro j
  obtain ⟨p,m,rfl⟩ := w.maps.2 _ (g.inside _ j).1
  exact ⟨_,m,⟨m,j⟩,rfl⟩

theorem local_view (w : selectedChecks V P L H A U f forms l)
    (h : Universe V k χ H) (s : Cross.Stage V P L T D₀ Q R a)
    (m : V.mem a A) (d : V.Product U U D)
    (g : LocalFilter V (V.app f Q) (V.app f L) U I)
    (vis : Visible e G₀ I) :
    PrefixView s k χ H A U f D forms (fragmentList ++ l) e (pullLocal V A f I) G₀ := by
  have z := pulled_filter w.1.c g
  exact ⟨w.1,w.2.1,h,m,d,z.symm ▸ g,z.symm ▸ vis⟩

theorem realized_fragment [Countable V.obj]
    (w : selectedChecks V P L H A U f forms l)
    (h : Universe V k χ H) (s : Cross.Stage V P L T D₀ Q R a)
    (m : V.mem a A) (d : V.Product U U D)
    (g : LocalFilter V (V.app f Q) (V.app f L) U I)
    (vis : Visible e G₀ I) :
    let X := readDomain e D G₀
    FirstTrace.Fragment E X ∧ E.sub (e.j U) X ∧ Count E X ∧
    (∃ b, E.Map b E.omega X ∧ E.Onto b E.omega X) ∧
    (∀ φ, cutSentence φ ∈ l → admitsCut E X φ) ∧
    readings V A E (localValue e G₀ f) X := by
  let v := local_view w h s m d g vis
  obtain ⟨_,b,_,n,j,y⟩ := v.realized
  exact ⟨v.fragment w.2.2 (fun _ m => List.mem_append_left _ m),b,n,j,
    fun _ r => v.separates (List.mem_append_right _ r),y⟩

end IU13B2.Dyadic.InternalTree.Loom
