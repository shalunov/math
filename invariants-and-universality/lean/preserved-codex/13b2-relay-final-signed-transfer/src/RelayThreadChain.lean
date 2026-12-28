import RelayThreadExists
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

theorem through.ordered_comp (cl : Clock V A Ω f J) (it : Iteration V P L T D₀)
    (h : station V P L A J f i b N F) (t : station V P L A J f j q K B)
    (z : station V P L A J f a r S Z)
    (d : through V P L f i b N F j q K B) (e : through V P L f j q K B a r S Z) :
    through V P L f i b N F a r S Z := by
  have m := cl.map
  obtain ⟨Q,_,c,_,_⟩ := h.get m
  obtain ⟨R,_,c',_,_⟩ := t.get m
  obtain ⟨x,y,v⟩ := d.read m c
  obtain ⟨x',y',v'⟩ := e.read m c'
  have u := cl.order _ _ h.2.1 t.2.1 d.1 h.1 (.inl t.1)
  have b' := (it.projections.restrict _ (cl.inside _ t.2.1 t.1) _ _ z.condition x').2.1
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
    (it.projections.restrict _ (cl.inside _ h.2.1 h.1) _ _ t.condition x).2.1⟩)
  exact it.transitive _ _ _ a₁ k (by rw [un _ m']; exact j₀) (a₂ _ i₀) ((v o G g q' _ i₀).2 _ m')

theorem RouteIn.ordered_cohere [Countable V.obj] (r : RouteIn V P L A J f π g)
    (cl : Clock V A Ω f J) (it : Iteration V P L T D₀)
    (n₀ : V.mem n V.omega) (m₀ : V.mem m V.omega) (le : V.sub n m)
    (p : cell V g n i b N F) (t : cell V g m j q K B) :
    through V P L f i b N F j q K B := by
  have h := r.sound _ _ _ _ _ n₀ p
  have a : ∀ x, V.mem x V.omega → V.mem n x →
      ∃ j q K B, cell V g x j q K B ∧ through V P L f i b N F j q K B := by
    refine V.induct (push n (push g (push P (push L (push f (push i (push b (push N (V.env F)))))))))
      (fun s => V.mem (s 1) (s 0) → ∃ j q K B, cell V (s 2) (s 0) j q K B ∧
        through V (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) j q K B)
      (by repeat first | apply dThrough | apply dCell | apply ZFCModel.D.imp | apply ZFCModel.D.atom | apply ZFCModel.D.some | apply ZFCModel.D.both)
      (fun l => (V.laws.empty_spec _ l).elim) ?_
    intro x x₀ ih l
    have v : ∃ j q K B, cell V g x j q K B ∧ through V P L f i b N F j q K B := by
      rcases (V.mem_succ _ _).mp l with e|e
      · exact ih e
      change n = x at e
      rw [← e]
      exact ⟨_,_,_,_,p,through.self it h⟩
    obtain ⟨_,_,_,_,j₀,d⟩ := v
    obtain ⟨_,_,_,_,l₀,e,_⟩ := r.move _ _ _ _ _ x₀ j₀
    exact ⟨_,_,_,_,l₀,through.ordered_comp cl it h (r.sound _ _ _ _ _ x₀ j₀)
      (r.sound _ _ _ _ _ (V.laws.infinity.1.2 _ x₀) l₀) d e⟩
  rcases V.omega_ord.2.2 _ _ n₀ m₀ with rfl|k|k
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := r.unique p t
    exact through.self it h
  · obtain ⟨_,_,_,_,u,d⟩ := a _ m₀ k
    obtain ⟨rfl,rfl,rfl,rfl⟩ := r.unique u t
    exact d
  exact (not_self (le _ k)).elim

end IU13B2.Dyadic.InternalTree.Loom
