import RelayAlignLimit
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

theorem Reindex.aligned_base [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (req : ∀ θ ∈ priorRequests, θ ∈ forms) (cl : Clock V A Ω ρ J)
    (top : V.mem (V.app ρ J) V.omegaTwo ∨ V.app ρ J = V.omegaTwo)
    (o : V.Ordinal J) (sub : V.sub J V.omegaTwo) (j₀ : V.mem J V.omegaTwo ∨ J = V.omegaTwo)
    (a₀ : V.mem J A) (lim : NoLast V J) (nz : V.mem V.empty J)
    (cut : Cut V P J R) (c : Cut V P (V.app ρ J) Y) (m : V.mem p R) (a : V.mem p A) :
    ∃ q K, V.mem q Y ∧ boundedRows V A Y K ∧ cutRecords V P L A U f ρ V.omega V.empty V.empty J q K ∧
      necessary V P L q (fun G => LocalFilter V R L A (projectedHit V K G) ∧
        p ∈ projectedHit V K G) := by
  obtain ⟨Q,d⟩ := cut_exists V P V.empty
  have z := w.basic.1
  have v := (cl.map.2 _ z).2
  rw [cl.starts] at v
  have y := w.aligned_limit cl sys top req o sub j₀ a₀ lim (w.all_aligned sys req cl o sub) nz z
  obtain ⟨p₀,p₁⟩ := (cut _).mp m
  obtain ⟨q,K,h,⟨s,_⟩,u⟩ := y _ _ _ _ _ _ v (cl.map.2 _ a₀).2 d d cut c _ _ _
    (init_agenda sys.iter z d p₀ a)
  refine ⟨q,K,s.1,s.2.1,u,?_⟩
  intro _ G g l
  obtain ⟨t,_,k⟩ := s.2.2.2 _ G g l
  have e' := ((d _).mp (blank_at sys.iter d)).1
  have z₀ := g.weaker _ l _ ⟨g.valid _ l,e',(sys.iter.projections.restrict _ (sub _ nz) _ _ (g.valid _ l) h).2.1⟩
  exact ⟨t,k _ ⟨_,z₀,(singleton_entry _ _ _ _ _).mpr ⟨rfl,rfl⟩⟩ _ (earlier_prefix sys.iter p₀ p₁)⟩

theorem Reindex.aligned_whole [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (req : ∀ θ ∈ priorRequests, θ ∈ forms)
    (c : Cut V P (V.app f V.omegaTwo) Y) (m : V.mem p P) (a : V.mem p A) :
    ∃ q K, V.mem q Y ∧ boundedRows V A Y K ∧
      cutRecords V P L A U f f V.omega V.empty V.empty V.omegaTwo q K ∧
      ∀ I, Generic (internalOrder (cut_order sys.iter.orderOn c)) I → q ∈ I →
        LocalFilter V P L A (projectedHit V K I) ∧ p ∈ projectedHit V K I := by
  have u := w.time_in w.height (.inr rfl)
  have o := V.laws.omegaTwo_spec.1.1
  obtain ⟨q,K,b,k,l,j⟩ := w.aligned_base sys req w.clock (.inl u) o (refl _) (.inr rfl)
    w.height (fun _ h => next_coord h) (o.1 _ u _ (own_height w.pick.1.c w.height).2.1)
    (whole sys.iter) c m a
  refine ⟨_,_,b,k,l,?_⟩
  intro I g i
  obtain ⟨y,t⟩ := (c _).mp b
  obtain ⟨G,h,rfl,e⟩ := lift_given sys.iter u c g y (earlier_prefix sys.iter y t) i
  rw [k.cut G]
  exact j _ G h e

theorem Reindex.aligned_return [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    {forms' : List Formula} {H' D' χ' k' : V.obj}
    (v : Reindex V P L k' χ' H' A₁ U₀ f₀ D' forms')
    (req : ∀ θ ∈ priorRequests, θ ∈ forms')
    (small : V.sub (V.app f V.omegaTwo) A₁) (top : V.mem (V.app f V.omegaTwo) A₁)
    (c : Cut V P (V.app f V.omegaTwo) Y) (m : V.mem p Y) (a : V.mem p A₁) :
    ∃ ρ q K σ, Clock V A₁ A ρ (V.app f V.omegaTwo) ∧
      V.app ρ (V.app f V.omegaTwo) = V.omegaTwo ∧
      (∀ a, V.mem a A → V.mem a V.omegaTwo → V.app ρ (V.app f a) = a) ∧
      V.mem q P ∧ boundedRows V A₁ P K ∧ namesRows V A₁ f₀ P K σ ∧
      cutRecords V P L A₁ U₀ f₀ ρ V.omega V.empty V.empty (V.app f V.omegaTwo) q K ∧
      ∀ G, ∀ g : Generic (internalOrder sys.iter.orderOn) G, q ∈ G →
        let X := projectedHit V K G
        LocalFilter V Y L A₁ X ∧ p ∈ X ∧
        Visible (checkInclusion (Cross.graph sys.iter.orderOn) g) (g.name σ) (ownFilter V A₁ f₀ X) := by
  obtain ⟨ρ,cl,e,l⟩ := w.inverse_clock small top
  have u := w.time_in w.height (.inr rfl)
  have o := V.laws.omegaTwo_spec.1.1
  have z : Cut V P (V.app ρ (V.app f V.omegaTwo)) P := by rw [e]; exact whole sys.iter
  obtain ⟨q,K,b,k,j,d⟩ := v.aligned_base sys req cl (.inr e) (ord_mem o u) (o.1 _ u) (.inl u)
    top w.cut_limit (own_height w.pick.1.c w.height).2.1 c z m a
  obtain ⟨σ,r⟩ := name_rows v.pick.1.c P K
  refine ⟨ρ,q,K,σ,cl,e,l,b,k,r,j,?_⟩
  intro G g h X
  have t := d _ G g h
  have s : namesRows V A₁ f₀ (Cross.graph sys.iter.orderOn).carrier K σ := by
    rwa [graph_carrier]
  exact ⟨t.1,t.2,rows_visible s g (fun _ _ => Iff.rfl)⟩

end IU13B2.Dyadic.InternalTree.Loom
