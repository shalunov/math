import RelayEnvelope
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

theorem PrefixView.exact_prefix
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (j : ∀ φ ∈ asks ciForkSet, φ ∈ forms) (i : V.mem R A)
    (h : Hits V R L A I)
    (y : ∀ x ∈ I, V.mem x R ∧ ∃ b, V.mem b A ∧ b ∈ G ∧ Bank13B2.Prefix V x a b) :
    segment V (envelope V A R L I) Q = Reading.Trace V A G := by
  have r := (v.w.cuts _ _ v.pos s₁.left).1
  have t := (own_local v.w.c v.large.transitive v.w.dense r v.w.oldOrder).mp v.gen
  have sub := cut_inside s₁.left s₁.right (fun _ m => (V.mem_succ _ _).mpr (.inl m))
  have proj := cut_projection s₁.it (ord_mem V.laws.omegaTwo_spec.1.1 s₁.next) s₁.right
  ext p
  constructor
  · rintro ⟨⟨m,_,x,n,b⟩,k⟩
    obtain ⟨xm,u,i₀,g,pr⟩ := y _ n
    obtain ⟨_,_,l,_⟩ := proj.restrict _ s₁.here _ _ xm pr
    exact t.weak _ ⟨i₀,g⟩ _ m k (l _ (sub _ k) ((s₁.left _).mp k).2 b)
  intro m
  obtain ⟨n,k⟩ := t.inside _ m
  obtain ⟨_,u,b⟩ := old_fork v.w.c v.large j i v.w.oldOrder n n
  obtain ⟨x,d,_,z⟩ := h _ u (fork_is_dense (cut_order s₁.it.orderOn s₁.right) (sub _ k) b)
  refine ⟨⟨n,sub _ k,_,d,?_⟩,k⟩
  obtain ⟨xm,w,o,g,pr⟩ := y _ d
  apply ((b _).mp z).2.1.resolve_right
  intro no
  obtain ⟨w',a',s,l⟩ := t.directed _ ⟨o,g⟩ _ m
  have u' := (t.inside _ a').2
  obtain ⟨_,m',e',l'⟩ := (proj.restrict _ s₁.here _ _ xm pr).2.2.2 _
    (sub _ u') ((s₁.left _).mp u').2 s
  exact no ⟨_,m',e',(cut_order s₁.it.orderOn s₁.right).transitive _ _ _ m' (sub _ u') (sub _ k) l' l⟩

end IU13B2.Dyadic.InternalTree.Loom
