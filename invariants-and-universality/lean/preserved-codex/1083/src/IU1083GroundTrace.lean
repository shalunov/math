import IU1083TraceNodes

/-! Pointwise agreement for all ground codes on all ground reals. -/
noncomputable section
namespace IU1083.FO.GroundTrace
open IU1082 IUActualGroundForcing ZFSet Represented Numbers Text Streams IU1082.Square
variable {M F : Z}

def Done (M : Z) (a : Code) := ∃ F ∈ M, Valid M (reals M) F ∧ pair a.raw (trace M a) ∈ F

theorem adjoin (b : Basic M) (a : Code) (ha : a.raw ∈ M) (ht : trace M a ∈ M)
    (hf : F ∈ M) (h : Valid M (reals M) F) (k : Node M (reals M) F a.raw (trace M a)) :
    Done M a := by
  have s : F ⊆ insert (pair a.raw (trace M a)) F := fun _ p => mem_insert_of_mem _ p
  refine ⟨_,Numbers.append b (b.pair ha ht) hf,?_,mem_insert _ _⟩
  intro z hz
  rcases mem_insert_iff.mp hz with rfl|e
  · exact ⟨_,ha,_,ht,rfl,widen s k⟩
  obtain ⟨x,hx,y,hy,p,t⟩ := h z e
  exact ⟨_,hx,_,hy,p,widen s t⟩

theorem merge : ∀ᶠ M in finiteZFC, ∀ a : ℕ → Code,
    graph (fun i => (a i).raw) ∈ M → (∀ i, Done M (a i)) →
    ∃ F ∈ M, Valid M (reals M) F ∧ ∀ i, pair (a i).raw (trace M (a i)) ∈ F := by
  have d : Represented (fun M (e : Env 4) => Valid M (e 3) (e 0) ∧
      ∃ x ∈ M, pair (e 1) x ∈ e 2 ∧ ∃ y ∈ M, pair x y ∈ e 0) := by
    apply both
    · apply valid_def
    apply Represented.some
    apply both
    · apply pairMem
    apply Represented.some
    apply pairMem
  filter_upwards [basic,Boundary.choose d,Streams.image] with M b k s a ha t
  obtain ⟨f,hf,r⟩ := k _ ((nilIn.push (domain_mem b)).push ha) (by
    intro i
    obtain ⟨F,hF,v,e⟩ := t i
    exact ⟨F,hF,v,_,graph_value b ha i,(mem_graph _ _ _).mpr rfl,_,(at_edge v e).2,e⟩)
  refine ⟨_,b.union _ (s _ hf),?_,?_⟩
  · intro z hz
    obtain ⟨v,hv,u⟩ := mem_sUnion.mp hz
    obtain ⟨i,rfl⟩ := mem_range.mp hv
    obtain ⟨x,hx,y,hy,e,j⟩ := (r i).1 _ u
    exact ⟨_,hx,_,hy,e,widen (fun _ t => mem_sUnion.mpr ⟨_,mem_range_self i,t⟩) j⟩
  · intro i
    obtain ⟨v,x,_,e,y,_,j⟩ := r i
    obtain rfl := (mem_graph _ i x).mp e
    exact mem_sUnion.mpr ⟨_,mem_range_self i,
      (TraceGraph.agree (correct b v) (a i) y j) ▸ j⟩

theorem family : ∀ᶠ M in finiteZFC, ∀ a : ℕ → Code,
    graph (fun i => (a i).raw) ∈ M → (∀ i, Done M (a i)) →
    ∃ F ∈ M, Valid M (reals M) F ∧ graph (fun i => trace M (a i)) ∈ M ∧
      ∀ i, pair (a i).raw (trace M (a i)) ∈ F := by
  have d : Represented (fun M (e : Env 4) => ∃ x ∈ M,
      pair (e 1) x ∈ e 2 ∧ pair x (e 0) ∈ e 3) := by
    apply Represented.some
    apply both <;> apply pairMem
  filter_upwards [basic,merge,make d] with M b s k a ha t
  obtain ⟨F,hf,v,r⟩ := s a ha t
  refine ⟨F,hf,v,k _ ((nilIn.push hf).push ha) _ ?_,r⟩
  intro i
  refine ⟨(at_edge v (r i)).2,fun z _ => ?_⟩
  constructor
  · rintro ⟨x,_,e,u⟩
    obtain rfl := (mem_graph (fun n => (a n).raw) i x).mp e
    exact ((correct b v).agree _ _ u).symm
  · rintro rfl
    exact ⟨_,graph_value b ha i,(mem_graph _ _ _).mpr rfl,r i⟩

theorem done : ∀ᶠ M in finiteZFC, ∀ a : Code, a.raw ∈ M → Done M a := by
  filter_upwards [basic,family,Streams.image,(member (n := 2) 1 0).sep,
    (member (n := 2) 0 1).no.sep] with M b s t bit neg a
  have hm := domain_mem b
  induction a with
  | bit i =>
    intro hi
    have ht : trace M (.bit i) ∈ M := bit _ (nilIn.push hi) _ hm
    exact adjoin b _ hi ht b.empty (fun z hz => (notMem_empty z hz).elim)
      (.inl ⟨⟨i,rfl⟩,fun _ _ => mem_sep⟩)
  | neg a ih =>
    intro ha
    have hx : a.raw ∈ M := (components b.trans (Numbers.singleton b ha)
      (mem_singleton.mpr (rfl : pair (nat 0) a.raw = _))).2
    obtain ⟨F,hf,v,r⟩ := ih hx
    have h := (at_edge v r).2
    exact adjoin b _ ha (neg _ (nilIn.push h) _ hm) hf v
      (.inr (.inl ⟨_,hx,rfl,_,h,r,fun _ _ => mem_sep⟩))
  | join a ih =>
    intro ha
    have hg : graph (fun i => (a i).raw) ∈ M := (components b.trans
      (Numbers.singleton b ha) (mem_singleton.mpr
        (rfl : pair (nat 1) (graph fun i => (a i).raw) = _))).2
    obtain ⟨F,hf,v,u,r⟩ := s a hg (fun i => ih _ (graph_value b hg i))
    refine adjoin b _ ha (b.union _ (t _ u)) hf v (.inr (.inr ⟨_,hg,rfl,_,u,
      Boundary.seq_graph b u,?_,?_⟩))
    · rintro _ _ ⟨i,rfl⟩
      exact ⟨_,graph_value b hg i,_,graph_value b u i,(mem_graph _ _ _).mpr rfl,
        (mem_graph _ _ _).mpr rfl,r i⟩
    · intro z _
      rw [trace,mem_sUnion]
      constructor
      · rintro ⟨w,hw,h⟩
        obtain ⟨i,rfl⟩ := mem_range.mp hw
        exact ⟨_,natural b i,⟨i,rfl⟩,_,graph_value b u i,(mem_graph _ _ _).mpr rfl,h⟩
      · rintro ⟨_,_,⟨i,rfl⟩,w,_,e,h⟩
        exact ⟨w,mem_range.mpr ⟨i,(mem_graph _ _ _).mp e⟩,h⟩

theorem traces : ∀ᶠ M in finiteZFC, TraceFragment M := by
  filter_upwards [basic,family,done,sectionAt,sections] with M b f d h k
  refine ⟨?_,h,k⟩
  intro a ha
  obtain ⟨F,hf,v,u,r⟩ := f a ha fun i => d _ (graph_value b ha i)
  exact ⟨F,hf,correct b v,_,u,r⟩

theorem agreement : ∀ᶠ M in finiteZFC, Price.Agreement M := by
  filter_upwards [codes,done] with M c t a ha
  obtain ⟨_,_,h,k⟩ := t a ha
  exact ⟨Price.exact_mass c ha,_,(at_edge h k).2,fun x hx => mem_trace ⟨x,hx⟩ a⟩

end IU1083.FO.GroundTrace
