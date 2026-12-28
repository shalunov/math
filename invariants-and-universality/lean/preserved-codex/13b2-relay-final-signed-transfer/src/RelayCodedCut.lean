import RelayFamilies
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

noncomputable def request {J : LocalProperty} (j : codesIn J) : Formula :=
  cutSentence (Classical.choose j)

def canCut (V : ZFCModel.{0}) (H : V.obj) (J : LocalProperty) :=
  ∀ x, V.mem x H → ∀ r : Nat → V.obj, (∀ n, V.mem (r n) H) →
    ∃ y, V.mem y H ∧ ∀ z, V.mem z y ↔ V.mem z x ∧ J V H (push z r)

theorem PrefixView.accept [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    {J : LocalProperty} (j : codesIn J) (u : request j ∈ l) :
    canCut E (readDomain e D G₀) J := by
  intro x i r m
  obtain ⟨_,a,g⟩ := v.separates (φ := Classical.choose j) u _ i _ m
  refine ⟨_,a,fun t => (g _).trans (and_congr_right fun w => ?_)⟩
  exact Classical.choose_spec j E _ v.realized.1 _ (in_push r m (v.realized.1 _ i _ w))

theorem ciCell {J : LocalProperty} (j : codesIn J) : codesIn (fun V H r =>
    ∃ x y, r 0 = V.ordered x y ∧ J V H (push y (push x r))) := by
  apply ciChange (ciSome (ciSome (ciAnd (ciOrdered 2 1 0) j)))
  intro V H h r m
  constructor
  · exact fun ⟨_,_,_,_,g⟩ => ⟨_,_,g⟩
  rintro ⟨x,y,l,z⟩
  obtain ⟨a,b⟩ := Fragment.components h (l ▸ m 0 : V.mem (V.ordered x y) H)
  exact ⟨_,a,_,b,l,z⟩

theorem cell_cut (h : FirstTrace.Fragment V H) (i : V.mem x H) (d : V.mem y H)
    {J : LocalProperty}
    (c : canCut V H (fun V H r => ∃ x y, r 0 = V.ordered x y ∧ J V H (push y (push x r))))
    (r : Nat → V.obj) (m : ∀ n, V.mem (r n) H) :
    ∃ B, V.mem B H ∧ V.Rel x y B (fun u v =>
      J V H (push v (push u (push (V.ordered u v) r)))) := by
  obtain ⟨_,w,s⟩ := h.product i d
  obtain ⟨_,q,a⟩ := c _ w r m
  refine ⟨_,q,fun _ i => (s _).mp (((a _).mp i).1),?_⟩
  intro u v b n
  refine ⟨fun i => ?_,fun j => (a _).mpr ⟨(s _).mpr ⟨_,_,b,n,rfl⟩,_,_,rfl,j⟩⟩
  obtain ⟨_,_,_,e,k⟩ := (a _).mp i
  change V.ordered u v = V.ordered _ _ at e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  exact k

end IU13B2.Dyadic.InternalTree.Loom
