import RelayRunExists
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

theorem station.condition (s : station V P L A J f i b N F) : V.mem b P := by
  obtain ⟨_,_,_,_,_,_,_,c,g⟩ := s
  exact ((c _).mp g.1).1

theorem station.always (s : station V P L A J f i b N F) (c : Cut V P i Q) :
    necessary V P L b (current V P L A i Q N F) := by
  obtain ⟨_,_,_,_,_,_,c',_,r⟩ := s
  obtain rfl := cut_unique c c'
  exact r.2.2.2

theorem station.active (s : station V P L A J f i b N F) :
    necessary V P L b (agenda V P A F) := by
  obtain ⟨_,_,_,_,_,_,_,_,r⟩ := s
  exact fun o G g h => (r.2.2.2 o G g h).2.1

theorem through.read (d : through V P L f i b N F j q K B) (m : V.Map f A U)
    (c : Cut V P i Q) : Bank13B2.Prefix V q (V.app f i) b ∧
    necessary V P L q (agrees V Q N K) ∧ necessary V P L q (improves V P L F B) := by
  obtain ⟨_,_,_,v,t,h⟩ := d
  obtain rfl := cut_unique c t
  rw [map_at m v]
  exact h

theorem through.self (it : Iteration V P L T D₀) (s : station V P L A J f i b N F) :
    through V P L f i b N F i b N F := by
  have a := s.active
  obtain ⟨_,_,_,_,_,v,t,c,g⟩ := s
  obtain ⟨u,r⟩ := (c _).mp g.1
  refine ⟨refl _,_,_,v,t,earlier_prefix it u r,fun _ _ _ _ _ _ => Iff.rfl,?_⟩
  intro o G h i p x
  obtain ⟨_,d,_,_,y⟩ := a o G h i
  rw [y _ x]
  exact ⟨d,fun _ z => (y _ z).symm ▸ it.orderOn.refl _ d⟩

theorem through.comp (w : Reindex V P L k χ H A U f D forms) (it : Iteration V P L T D₀)
    (sub : V.sub J V.omegaTwo)
    (h : station V P L A J f i b N F) (t : station V P L A J f j q K B)
    (z : station V P L A J f a r S Z)
    (d : through V P L f i b N F j q K B) (e : through V P L f j q K B a r S Z) :
    through V P L f i b N F a r S Z := by
  have m := w.pick.1.c.maps.1
  obtain ⟨Q,_,c,_,_⟩ := h.get m
  obtain ⟨R,_,c',_,_⟩ := t.get m
  obtain ⟨x,y,v⟩ := d.read m c
  obtain ⟨x',y',v'⟩ := e.read m c'
  have u := CollapseSub w.pick.1.c h.2.1 t.2.1 d.1
  have b' := (it.projections.restrict _ (w.shorter t.2.1 (sub _ t.1)).2.2.1 _ _ z.condition x').2.1
  refine ⟨fun _ k => e.1 _ (d.1 _ k),_,_,(m.2 _ h.2.1).2,c,prefix_trans u x' x,?_,?_⟩
  · intro o G g l p p₀
    have q' := g.weaker _ l _ ⟨z.condition,t.condition,b'⟩
    exact (y' o G g l _ (cut_inside c c' d.1 _ p₀)).trans (y o G g q' _ p₀)
  intro o G g l p p₀
  have q' := g.weaker _ l _ ⟨z.condition,t.condition,b'⟩
  obtain ⟨_,k,_,i₀,_⟩ := t.active o G g q'
  obtain ⟨a₁,a₂⟩ := v' o G g l _ p₀
  refine ⟨a₁,?_⟩
  intro r' m'
  obtain ⟨_,j₀,_,_,un⟩ := h.active o G g (g.weaker _ q' _ ⟨t.condition,h.condition,
    (it.projections.restrict _ (w.shorter h.2.1 (sub _ h.1)).2.2.1 _ _ t.condition x).2.1⟩)
  exact it.transitive _ _ _ a₁ k (by rw [un _ m']; exact j₀) (a₂ _ i₀) ((v o G g q' _ i₀).2 _ m')

end IU13B2.Dyadic.InternalTree.Loom
