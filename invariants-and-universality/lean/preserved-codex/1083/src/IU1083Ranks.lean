import IU1083Recursion

/-! Certificates for ranks in the actual model. The two local clauses
are positive in the certificate graph, allowing unions of certificates. -/
noncomputable section
namespace IU1083.FO.Ranks
open IU1082 IUActualGroundForcing ZFSet Represented
variable {M F H x b : Z} {n : ℕ}

def reaches (M F x z : Z) := ∃ y ∈ x, ∃ v ∈ M, pair y v ∈ F ∧ (z = v ∨ z ∈ v)
def node (M F x b : Z) :=
  (∀ y ∈ x, ∃ v ∈ M, pair y v ∈ F ∧ v ∈ b ∧ ∀ z ∈ v, z ∈ b) ∧
  ∀ z ∈ b, reaches M F x z
def valid (M F : Z) := ∀ e ∈ F, ∃ x ∈ M, ∃ b ∈ M, e = pair x b ∧ node M F x b
def cert (M F x : Z) := valid M F ∧ ∃ b ∈ M, pair x b ∈ F

theorem reaches_def (f x z : Fin n) :
    Represented (fun M e => reaches M (e f) (e x) (e z)) := by
  unfold reaches
  apply existsIn
  apply Represented.some
  apply both
  · apply pairMem
  apply either
  · apply equal
  · apply member

theorem valid_def (f : Fin n) : Represented (fun M e => valid M (e f)) := by
  unfold valid node
  apply allIn
  apply Represented.some
  apply Represented.some
  apply both
  · apply pairEq
  apply both
  · apply allIn
    apply Represented.some
    apply both
    · apply pairMem
    apply both
    · apply member
    apply allIn
    apply member
  apply allIn
  apply reaches_def

theorem widen (h : F ⊆ H) (k : node M F x b) : node M H x b := by
  constructor
  · intro y hy
    obtain ⟨v,hv,t,u⟩ := k.1 y hy
    exact ⟨v,hv,h t,u⟩
  · intro z hz
    obtain ⟨y,hy,v,hv,t,u⟩ := k.2 z hz
    exact ⟨y,hy,v,hv,h t,u⟩

theorem at_pair (v : valid M F) (h : pair x b ∈ F) : node M F x b := by
  obtain ⟨_,_,_,_,e,k⟩ := v _ h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact k

theorem correct (v : valid M F) (x b : Z) (e : pair x b ∈ F) :
    b = x.rank.toZFSet := by
  induction x using ZFSet.inductionOn generalizing b with
  | _ x ih =>
    have r := at_pair v e
    apply ZFSet.ext
    intro z
    rw [Ordinal.mem_toZFSet_iff]
    constructor
    · intro hz
      obtain ⟨y,hy,w,_,g,k⟩ := r.2 z hz
      rw [ih y hy _ g] at k
      rcases k with rfl|k
      · exact ⟨_,rank_lt_of_mem hy,rfl⟩
      obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp k
      exact ⟨a,ha.trans (rank_lt_of_mem hy),rfl⟩
    · rintro ⟨o,ho,rfl⟩
      obtain ⟨y,hy,h⟩ := lt_rank_iff.mp ho
      obtain ⟨w,_,g,hw,u⟩ := r.1 y hy
      rw [ih y hy _ g] at hw u
      rcases h.eq_or_lt with h|h
      · rwa [h]
      · exact u _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)

theorem children_graph : ∀ᶠ M in finiteZFC, ∀ x ∈ M,
    (∀ y ∈ x, ∃ F ∈ M, cert M F y) →
    ∃ F ∈ M, valid M F ∧ ∀ y ∈ x, ∃ v ∈ M, pair y v ∈ F := by
  have h : Represented (fun M (e : Env 2) => cert M (e 0) (e 1)) := by
    unfold cert
    apply both
    · apply valid_def
    apply Represented.some
    apply pairMem
  filter_upwards [basic,h.coll,(valid_def (n := 1) 0).sep] with M b c s x hx t
  obtain ⟨Y,hY,k⟩ := c _ nilIn x hx
  have hu := b.union _ (s _ nilIn _ hY)
  refine ⟨_,hu,?_,?_⟩
  · intro e he
    obtain ⟨F,hf,p⟩ := mem_sUnion.mp he
    obtain ⟨a,ha,r,hr,g,u⟩ := (mem_sep.mp hf).2 _ p
    exact ⟨a,ha,r,hr,g,widen (fun {_} he' => mem_sUnion.mpr ⟨F,hf,he'⟩) u⟩
  · intro y hy
    obtain ⟨F,hf,v,w,hw,p⟩ := k _ hy (t y hy)
    exact ⟨w,hw,mem_sUnion.mpr ⟨F,mem_sep.mpr ⟨hf,v⟩,p⟩⟩

theorem local_rank : ∀ᶠ M in finiteZFC, ∀ x ∈ M, ∀ F ∈ M,
    (∀ y ∈ x, ∃ v ∈ M, pair y v ∈ F) → ∃ b ∈ M, node M F x b := by
  filter_upwards [ground,(reaches_def (n := 3) 2 1 0).sep] with M g s x hx F hf k
  have h := child_mem hf g
  have hb := s _ ((nilIn.push hf).push hx) _ (g.union h (g.sUnion h))
  refine ⟨_,hb,?_,fun _ hz => (mem_sep.mp hz).2⟩
  intro y hy
  obtain ⟨v,hv,e⟩ := k y hy
  exact ⟨_,hv,e,mem_sep.mpr ⟨mem_union.mpr (.inl (right_bound e)),y,hy,v,hv,e,.inl rfl⟩,
    fun z hz => mem_sep.mpr ⟨mem_union.mpr (.inr (mem_sUnion.mpr ⟨v,right_bound e,hz⟩)),
      y,hy,v,hv,e,.inr hz⟩⟩

theorem ranks : ∀ᶠ M in finiteZFC, ∀ x ∈ M, x.rank.toZFSet ∈ M := by
  filter_upwards [basic,ground,children_graph,local_rank] with M b g c l x hx
  have t (u : Z) (hu : u ∈ M) : ∃ F ∈ M, cert M F u := by
    induction u using ZFSet.inductionOn with
    | _ u ih =>
      obtain ⟨F,hf,v,d⟩ := c u hu fun y hy => ih y hy (b.trans.mem_trans hy hu)
      obtain ⟨a,ha,h⟩ := l u hu F hf d
      have hs := g.union (g.singleton (g.pair hu ha)) hf
      have sub : F ⊆ ({pair u a} : Z) ∪ F := fun _ k => mem_union.mpr (.inr k)
      refine ⟨_,hs,?_,a,ha,mem_union.mpr (.inl (mem_singleton.mpr rfl))⟩
      intro e he
      rcases mem_union.mp he with k|k
      · exact ⟨_,hu,_,ha,mem_singleton.mp k,widen sub h⟩
      obtain ⟨y,hy,w,hw,p,r⟩ := v e k
      exact ⟨_,hy,_,hw,p,widen sub r⟩
  obtain ⟨F,_,v,w,hw,e⟩ := t x hx
  rwa [← correct v x w e]

end IU1083.FO.Ranks
