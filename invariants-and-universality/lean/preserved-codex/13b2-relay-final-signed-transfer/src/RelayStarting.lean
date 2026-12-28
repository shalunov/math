import RelayLastValid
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

theorem inactive_copy (s : Cross.Stage V P L T D₀ Q R a) (i : V.mem p R)
    (b : Bank13B2.Prefix V p a x) (h : ¬ ∃ z, V.atPair p a z) :
    V.mem p Q ∧ V.atPair L x p := by
  have m := (s.right _).mp i
  have e : early V p a := by
    intro k r
    rcases (V.mem_succ _ _).mp (m.2 _ r) with v|rfl
    · exact v
    exact (h r).elim
  refine ⟨(s.left _).mpr ⟨m.1,e⟩,(s.it.order _ _ (s.it.projections.restrict _ s.here _ _
    m.1 b).1 m.1).mpr ?_⟩
  exact fun _ _ d => ⟨_,(restrict_pair b _ _).mpr ⟨d,e _ ⟨_,d⟩⟩,.inl rfl⟩

theorem PrefixView.starts [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (o : Mounted s₁ N₀ Y₀ U₀ S₀) (j : Classical.choose ciLastValid ∈ l)
    (d : ∀ φ ∈ asks (ciEntry 1 2 0), φ ∈ forms)
    (p₀ : V.mem p A) (p₁ : V.mem p R) (x₀ : V.mem x A)
    (pr : Bank13B2.Prefix V p a x) (g : x ∈ G)
    {X₁ p₂ q₂ t r : E.obj} {W : Stock E}
    (z : FirstTrace.Roster E (readDomain e D G₀) X₁ p₂)
    (w : Portion E (readDomain e D G₀) W.Q q₂)
    (u : TripleDomain E (readDomain e D G₀) p₂ q₂ t r) (y : ∃ v, E.mem v t) :
    ∃ v, E.mem v t ∧ (p ∈ Reading.Trace V A G ∧ V.mem p Q ∨
      ∃ i, V.mem i A ∧ V.atPair p a i ∧ localValue e G₀ f i = v) := by
  by_cases h : ∃ i, V.atPair p a i
  · obtain ⟨i,b⟩ := h
    have c := v.w.c
    have b₀ := (Fragment.components v.large.transitive
      (v.large.transitive _ (c.hull.inside _ p₀) _ b)).2
    obtain ⟨i',i₀,n⟩ := obtain_old c v.large.transitive (ciEntry 1 2 0) d
      (push p (V.env a)) (in_push _ (fun _ => v.pos) p₀) ⟨i,b₀,b⟩
    exact ⟨_,v.last_valid o j p₁ i₀ x₀ pr n g z w u,.inr ⟨_,i₀,n,rfl⟩⟩
  obtain ⟨_,b⟩ := y
  obtain ⟨a,b'⟩ := inactive_copy s₁ p₁ pr h
  have t' := (own_local v.w.c v.large.transitive v.w.dense (v.w.cuts _ _ v.pos s₁.left).1
    v.w.oldOrder).mp v.gen
  exact ⟨_,b,.inl ⟨t'.weak _ ⟨x₀,g⟩ _ p₀ a b',a⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
