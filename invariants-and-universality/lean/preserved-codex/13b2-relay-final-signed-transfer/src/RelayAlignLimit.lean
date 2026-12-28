import RelayAlignCross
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

theorem Reindex.aligned_limit [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (cl : Clock V A Ω ρ J) (sys : System V P L T D₀ φ ψ)
    (top : V.mem (V.app ρ J) V.omegaTwo ∨ V.app ρ J = V.omegaTwo)
    (req : ∀ θ ∈ priorRequests, θ ∈ forms)
    (o : V.Ordinal J) (sub : V.sub J V.omegaTwo) (j₀ : V.mem J V.omegaTwo ∨ J = V.omegaTwo)
    (a₀ : V.mem J A) (lim : NoLast V J)
    (span : reachesCuts V P L A U f ρ J) (i₀ : V.mem i J) (i₁ : V.mem i A) :
    aligned V P L A U f ρ i J := by
  intro u v Q X R Y l m d x cut c b N F r
  have fm := cl.map
  obtain rfl := map_at fm l
  obtain rfl := map_at fm m
  obtain ⟨π,t,on'⟩ := w.basic.2.2.2.2.2.2.2.2.2
  have s : station V P L A J ρ i b N F := ⟨i₀,i₁,_,_,_,l,d,x,r⟩
  obtain ⟨g,p,n,plan⟩ := aligned_exists w sys.iter o sub cl span t s
  obtain ⟨q,y,h⟩ := p.ordered_fuse cl sys.iter o a₀ c
  obtain ⟨Z,z⟩ := p.index
  obtain ⟨K,k₀⟩ := prior_graph V A R Y L Z
  have a := V.laws.infinity.1.1
  have y₁ := w.cell_projects cl sys top req o sub j₀ a₀ lim cut c p on' z h k₀ a n d
  have y₂ := w.fusion_cuts cl sys top req o sub j₀ a₀ lim cut c p on' z h k₀ n plan
  refine ⟨q,K,(h _ _ _ _ _ a n).2,⟨⟨y,k₀.1,(s.ordered_read_subset cl o a₀ c).2,?_⟩,y₁⟩,y₂⟩
  intro _ G e q'
  obtain ⟨k,l',_⟩ := w.clock_rows cl sys top req o sub j₀ a₀ lim cut c p on' z h k₀ e q'
  have hit := p.passes_of h sys.iter.orderOn e q'
  have ag := s.active _ G e (hit _ _ _ _ _ a n)
  refine ⟨k,ag,?_⟩
  · intro y y' x' e'
    rw [l']
    obtain ⟨_,y₀,y₁,_,un⟩ := ag
    rw [← un _ y'] at y₀ y₁
    have jp := prefix_condition sys.iter y₀ o e'
    exact p.ordered_fulfil w cl o a₀ c z sys.iter sub e hit cut a n y'
      (w.basic.2.2.2.2.2.1 _ _ _ y₁ a₀ e') ((cut _).mpr ⟨jp,prefix_early e'⟩)
      ((sys.iter.order _ _ y₀ jp).mpr (fun i j u =>
        ⟨_,((restrict_pair e' i j).mp u).1,.inl rfl⟩))

theorem Reindex.aligned_to [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (req : ∀ θ ∈ priorRequests, θ ∈ forms)
    (cl : Clock V A Ω ρ δ) (o : V.Ordinal δ) (sub : V.sub δ V.omegaTwo)
    (j₀ : V.mem J δ) (j₁ : V.mem J A) (r : reachesCuts V P L A U f ρ J)
    (i₀ : V.mem i A) (l : V.sub i J) (i₁ : V.mem i δ) : aligned V P L A U f ρ i J := by
  have c := o.1 _ j₀
  have d := ord_mem o j₀
  have s : V.sub J V.omegaTwo := fun _ x => sub _ (c _ x)
  rcases o.2.2 _ _ i₁ j₀ with rfl|ij|ji
  · exact cl.aligned_identity sys.iter _ _ _
  · rcases split_ord d s with h|⟨k,u,rfl⟩
    · exact w.aligned_limit (cl.below o j₀) sys (.inl (cl.inside _ j₁ j₀)) req d s
        (.inl (sub _ j₀)) j₁ h r ij i₀
    have k₀ := s _ u
    have k₁ := w.basic.2.2.2.2.1 _ k₀ j₁
    have ik : V.sub i k := ((V.mem_succ _ _).mp ij).elim
      (V.laws.omegaTwo_spec.1.1.2.1 _ k₀ _) (fun g => g ▸ refl _)
    exact cl.alignJoin sys.iter sub i₀ k₁ (c _ u) i₁ ik (r _ _ ij i₀ u k₁ ik)
      (w.aligned_next sys cl sub k₁ (c _ u))
  exact (not_self (l _ ji)).elim

def alignedGap (V : ZFCModel.{0}) (P L A U f ρ w z δ j : V.obj) :=
  V.mem j A ∧ ∃ i, V.mem i δ ∧ V.mem i A ∧ V.sub i j ∧ ¬ passCuts V P L A U f ρ w z i j

theorem Reindex.all_aligned [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (req : ∀ θ ∈ priorRequests, θ ∈ forms)
    (cl : Clock V A Ω ρ δ) (o : V.Ordinal δ) (sub : V.sub δ V.omegaTwo) :
    reachesCuts V P L A U f ρ δ := by
  obtain ⟨B,p⟩ := V.cut δ (push P (push L (push A (push U (push f (push ρ (push V.omega
    (push V.empty (V.env δ)))))))))
    (fun s => alignedGap V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 0)) (by
      unfold alignedGap
      apply ZFCModel.D.both
      · apply ZFCModel.D.atom
      apply ZFCModel.D.some
      exact ZFCModel.D.both (ZFCModel.D.atom V 0 10) (ZFCModel.D.both (ZFCModel.D.atom V 0 4)
        (ZFCModel.D.both (ZFCModel.D.sub V 0 1) (ZFCModel.D.neg (dPassCuts V 2 3 4 5 6 7 8 9 0 1)))))
  change ∀ j, V.mem j B ↔ V.mem j δ ∧ alignedGap V P L A U f ρ V.omega V.empty δ j at p
  intro i j i₀ i₁ j₀ j₁ h
  by_contra no
  obtain ⟨x,y,min⟩ := V.laws.foundation _ (nonempty_set ((p _).mpr ⟨j₀,j₁,i,i₀,i₁,h,no⟩))
  obtain ⟨x₀,x₁,z,v,z₁,l,n⟩ := (p _).mp y
  apply n
  have s := o.1 _ x₀
  exact w.aligned_to sys req cl o sub x₀ x₁ (fun _ _ z' a b c d => Classical.byContradiction
    fun u => min _ b ((p _).mpr ⟨s _ b,c,_,s _ z',a,d,u⟩)) z₁ l v

end IU13B2.Dyadic.InternalTree.Loom
