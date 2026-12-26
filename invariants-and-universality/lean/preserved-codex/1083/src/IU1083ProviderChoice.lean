import IU1083ProviderInstances

/-! The published choice sentence asks for a function contained in the
given relation. Choose the first available second coordinate under an
ordinal enumeration of its range bound, then separate the graph. -/
noncomputable section
namespace IU1083.FO.Provider
open IU1082 IU1082.Conventional IUActualGroundForcing IUActualGroundForcing.Membership ZFSet
open Represented

def Selected (M X R a f e : Z) : Prop :=
  ∃ x ∈ X, ∃ y ∈ M, e = pair x y ∧ ∃ t ∈ a, pair y t ∈ f ∧
    ∀ u ∈ t, ¬∃ z ∈ M, pair x z ∈ R ∧ pair z u ∈ f

theorem selected_def : Represented (fun M (e : Env 5) =>
    Selected M (e 4) (e 3) (e 2) (e 1) (e 0)) := by
  unfold Selected
  apply existsIn
  apply Represented.some
  apply Represented.both
  · apply pairEq
  apply existsIn
  apply Represented.both
  · apply pairMem
  apply allIn
  apply no
  apply Represented.some
  apply Represented.both <;> apply pairMem

theorem uniformize : Holds MatrixSchema.choiceAxiom := by
  filter_upwards [basic,ground,baseFragment,selected_def.sep] with M b g h k
  apply (realize_iff (Sentences.emptyOrder b.trans b.empty) h _ (by decide)).mpr
  change ∀ X ∈ M, ∀ R ∈ M, (∀ x ∈ X, ∃ y ∈ M, pair x y ∈ R) →
    ∃ F ∈ M, (∀ e ∈ F, e ∈ R ∧ ∃ x ∈ X, ∃ y ∈ M, e = pair x y) ∧
      ∀ x ∈ X, ∃ y ∈ M, pair x y ∈ F ∧ ∀ z ∈ M, pair x z ∈ F → z = y
  intro X hx R hr total
  obtain ⟨a,ha,o,f,hf,c⟩ := b.choice _ (child_mem hr g)
  have hm : R.sep (Selected M X R a f) ∈ M :=
    k _ ((((nilIn.push hx).push hr).push ha).push hf) R hr
  refine ⟨_,hm,?_,?_⟩
  · intro e he
    obtain ⟨v,x,u,y,w,p,_⟩ := mem_sep.mp he
    exact ⟨v,x,u,y,w,p⟩
  intro x h
  let W := {t : Z | t ∈ a ∧ ∃ y ∈ M, pair x y ∈ R ∧ pair y t ∈ f}
  have ne : W.Nonempty := by
    obtain ⟨y,hy,p⟩ := total x h
    obtain ⟨t,ht,q⟩ := c.onto _ (right_bound p)
    exact ⟨t,ht,y,hy,p,q⟩
  obtain ⟨t,⟨ht,y,hy,p,q⟩,m⟩ := mem_wf.has_min W ne
  refine ⟨y,hy,mem_sep.mpr ⟨p,x,h,y,hy,rfl,t,ht,q,fun u hu r =>
    m u ⟨o.mem_trans hu ht,r⟩ hu⟩,?_⟩
  intro z hz hz'
  obtain ⟨p',x',_,z',_,e,t',ht',q',m'⟩ := mem_sep.mp hz'
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  rcases (o.mem ht').mem_trichotomous (o.mem ht) with l|rfl|l
  · exact (m t' ⟨ht',z,hz,p',q'⟩ l).elim
  · exact c.single _ (right_bound p') _ (right_bound p) _ ht' q' q
  · exact (m' t l ⟨y,hy,p,q⟩).elim

theorem matrixBlock : ∀ s ∈ matrixSentences, Holds s := by
  intro s hs
  simp only [matrixSentences,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl
  · exact uniformize
  · exact replacement _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact replacement _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)

theorem baseBlock : ∀ s ∈ baseSentences, Holds s := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl|hs
  · filter_upwards [Sentences.axioms_hold] with M h
    exact h Sentences.infinity (by simp [Sentences.axioms])
  rcases List.mem_cons.mp hs with rfl|hs
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hs
  filter_upwards [models] with M h
  exact h c

end IU1083.FO.Provider
