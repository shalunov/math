import IU1083Evidence

/-! Collect child proof graphs, retain just the valid ones, and attach
the countable union node. Choice comes from the proved matrix operation. -/
noncomputable section
namespace IU1083.FO.Boundary
open IU1082 IUActualGroundForcing ZFSet Represented Numbers Text IU1083.Bracket Counts Streams
variable {M : Z} {n : ℕ}

theorem amalgamate : ∀ᶠ M in finiteZFC, ∀ (x l u : ℕ → Z),
    graph x ∈ M → graph l ∈ M → graph u ∈ M → (∀ i, Good M (x i) (l i) (u i)) →
    ∃ F ∈ M, Valid M F ∧ ∀ i, edge (x i) (l i) (u i) ∈ F := by
  have d : Represented (fun M (e : Env 5) => Valid M (e 0) ∧
      ∃ x ∈ M, ∃ l ∈ M, ∃ u ∈ M, pair (e 1) x ∈ e 2 ∧ pair (e 1) l ∈ e 3 ∧
        pair (e 1) u ∈ e 4 ∧ edge x l u ∈ e 0) := by
    apply both
    · apply valid_def
    apply Represented.some
    apply Represented.some
    apply Represented.some
    apply both
    · apply pairMem
    apply both
    · apply pairMem
    apply both
    · apply pairMem
    · apply edge_mem_def
  filter_upwards [basic,d.coll,(valid_def (n := 1) 0).sep] with M b c s x l u hx hl hu t
  obtain ⟨Y,hy,h⟩ := c _ (((nilIn.push hu).push hl).push hx) _ b.infinity
  have hv := s _ nilIn Y hy
  refine ⟨_,b.union _ hv,?_,?_⟩
  · intro z hz
    obtain ⟨F,hf,hz⟩ := mem_sUnion.mp hz
    obtain ⟨a,ha,r,hr,v,hv',e,k⟩ := (mem_sep.mp hf).2 _ hz
    exact ⟨_,ha,_,hr,_,hv',e,widen (fun _ k => mem_sUnion.mpr ⟨F,hf,k⟩) k⟩
  · intro i
    obtain ⟨F,hf,v,p⟩ := t i
    obtain ⟨G,hg,q,w,_,y,_,z,_,kw,ky,kz,m⟩ := h _ (nat_omega i)
      ⟨F,hf,v,_,graph_value b hx i,_,graph_value b hl i,_,graph_value b hu i,
        (mem_graph x i _).mpr rfl,(mem_graph l i _).mpr rfl,(mem_graph u i _).mpr rfl,p⟩
    rw [(mem_graph x i w).mp kw,(mem_graph l i y).mp ky,(mem_graph u i z).mp kz]
    exact mem_sUnion.mpr ⟨_,mem_sep.mpr ⟨hg,q⟩,m⟩

theorem join : ∀ᶠ M in finiteZFC, ∀ (a : ℕ → Code) (l u : ℕ → Z) (L U : Z) (n : ℕ),
    (Code.join a).raw ∈ M → graph l ∈ M → graph u ∈ M → L ∈ M → U ∈ M →
    (∀ i, Good M (a i).raw (l i) (u i)) → (∀ i, inside (u i) U) → finiteCover l n L →
    Good M (Code.join a).raw L U := by
  filter_upwards [basic,amalgamate] with M b c a l u L U n ha hl hu hL hU t v w
  have hg : graph (fun i => (a i).raw) ∈ M :=
    (components b.trans (Numbers.singleton b ha) (mem_singleton.mpr
      (rfl : pair (nat 1) (graph fun i => (a i).raw) = _))).2
  obtain ⟨F,hf,h,k⟩ := c _ _ _ hg hl hu t
  refine extend b hf h ha hL hU (.inr (.inr ⟨_,hg,rfl,_,hl,_,hu,seq_graph b hl,seq_graph b hu,
    ?_,_,natural b n,⟨n,rfl⟩,(inner_iff b hl n).mpr w⟩))
  rintro _ _ ⟨i,rfl⟩
  exact ⟨_,graph_value b hg i,_,graph_value b hl i,_,graph_value b hu i,
    (mem_graph _ _ _).mpr rfl,(mem_graph _ _ _).mpr rfl,(mem_graph _ _ _).mpr rfl,
    k i,(inside_iff b).mpr (v i)⟩

theorem select_rel : ∀ᶠ M in finiteZFC, ∀ R ∈ M,
    (∀ i, ∃ x, pair (nat i) x ∈ R) →
    ∃ s : ℕ → Z, graph s ∈ M ∧ ∀ i, pair (nat i) (s i) ∈ R := by
  have h : Represented (fun _ (e : Env 4) => ∃ i ∈ e 2, ∃ j ∈ e 2,
      e 0 = pair j i ∧ pair i (e 1) ∈ e 3) := by
    apply existsIn
    apply existsIn
    apply both
    · apply pairEq
    · apply pairMem
  filter_upwards [basic,ground,h.pairs,Streams.matrix] with M b g k c R hr t
  let H := pairSep (fun z x => ∃ i ∈ ZFSet.omega, ∃ j ∈ ZFSet.omega,
    z = pair j i ∧ pair i x ∈ R) (prod ZFSet.omega ZFSet.omega) (children R)
  have hh : H ∈ M := k _ ((nilIn.push hr).push b.infinity)
    _ (g.prod b.infinity b.infinity) _ (child_mem hr g)
  obtain ⟨s,hs,u⟩ := c H hh (by
    intro i j
    obtain ⟨x,hx⟩ := t j
    exact ⟨x,mem_pairSep.mpr ⟨_,pair_mem_prod.mpr ⟨nat_omega i,nat_omega j⟩,
      _,right_bound hx,rfl,_,nat_omega j,_,nat_omega i,rfl,hx⟩⟩)
  refine ⟨s 0,graph_value b hs 0,fun i => ?_⟩
  obtain ⟨_,_,_,_,e,_,_,_,_,rfl,hu⟩ := mem_pairSep.mp (u 0 i)
  obtain ⟨p,rfl⟩ := pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp p
  exact hu

theorem choose {p : Z → Env (n+2) → Prop} (h : Represented p) :
    ∀ᶠ M in finiteZFC, ∀ (e : Env n), In M e →
    (∀ i, ∃ x ∈ M, p M (Fin.cons x (Fin.cons (nat i) e))) →
    ∃ s : ℕ → Z, graph s ∈ M ∧ ∀ i, p M (Fin.cons (s i) (Fin.cons (nat i) e)) := by
  have q : Represented (fun M (a : Env (n+2)) =>
      p M (Fin.cons (a (Fin.succ 0)) (Fin.cons (a 0) (Fin.tail (Fin.tail a))))) := by
    apply sub h
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨Fin.succ 0,fun _ => rfl⟩
    | succ i =>
      cases i using Fin.cases with
      | zero => exact ⟨0,fun _ => rfl⟩
      | succ i => exact ⟨i.succ.succ,fun _ => rfl⟩
  filter_upwards [basic,h.coll,q.pairs,select_rel] with M b c k u e he t
  obtain ⟨Y,hy,v⟩ := c e he _ b.infinity
  have r := k e he _ b.infinity Y hy
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.tail_cons] at r
  obtain ⟨s,hs,f⟩ := u _ r (by
    intro i
    obtain ⟨x,hx,h⟩ := v _ (nat_omega i) (t i)
    exact ⟨x,mem_pairSep.mpr ⟨_,nat_omega i,x,hx,rfl,h⟩⟩)
  refine ⟨s,hs,fun i => ?_⟩
  obtain ⟨_,_,_,_,w,r⟩ := mem_pairSep.mp (f i)
  obtain ⟨rfl,rfl⟩ := pair_inj.mp w
  exact r

end IU1083.FO.Boundary
