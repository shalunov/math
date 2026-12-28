import RelaySuccessorAdvance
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

theorem CollapseSub (c : Collapse V H A U f forms)
    (m : V.mem i A) (n : V.mem j A) (h : V.sub i j) : V.sub (V.app f i) (V.app f j) := by
  intro x u
  obtain ⟨_,d,t,rfl⟩ := (c.graph.image m).mp u
  exact (c.reflects d n).mpr (h _ t)

theorem prefix_trans (h : V.sub i j) (k : Bank13B2.Prefix V p j q)
    (d : Bank13B2.Prefix V q i x) : Bank13B2.Prefix V p i x := by
  obtain ⟨y,r⟩ := prefix_exists V p i
  rw [prefix_eq d (below_prefix h k r)]
  exact r

theorem Reindex.advance_trans (w : Reindex V P L k χ H A U f D forms)
    (it : Iteration V P L T D₀)
    (i₀ : V.mem i A) (j₀ : V.mem j A) (j₁ : V.mem j V.omegaTwo)
    (h : V.sub i j) (x : advance V P L A f i j) (y : advance V P L A f j a) :
    advance V P L A f i a := by
  intro u v Q X R Y l m c e n d b N F r
  obtain rfl := map_at w.pick.1.c.maps.1 l
  obtain ⟨B,z⟩ := cut_exists V P j
  obtain ⟨C,t⟩ := cut_exists V P (V.app f j)
  have g := (w.pick.1.c.maps.1.2 _ j₀).2
  obtain ⟨q,K,q₀,pq,hq⟩ := x _ _ _ _ _ _ l g c e z t _ _ _ r
  obtain ⟨p,M,p₀,pr,hr⟩ := y _ _ _ _ _ _ g m z t n d _ _ _ pq
  refine ⟨p,M,prefix_trans (CollapseSub w.pick.1.c i₀ j₀ h) p₀ q₀,pr,?_⟩
  intro o G g' p' r' u'
  have p₁ := ((d _).mp pr.1).1
  have q' := g'.weaker _ p' _ ⟨p₁,((t _).mp pq.1).1,
    (it.projections.restrict _ (w.shorter j₀ j₁).2.2.1 _ _ p₁ p₀).2.1⟩
  exact (hr o _ g' p' _ (cut_inside c z h _ u')).trans (hq o _ g' q' _ u')

end IU13B2.Dyadic.InternalTree.Loom
