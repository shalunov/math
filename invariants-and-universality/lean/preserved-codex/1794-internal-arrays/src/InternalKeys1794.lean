import InternalSpaces1794

/-! Ground-keyed graphs in the internal function set. In particular
there are no extra pairs in a member of the function set. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

variable {a b x y f : Name B}
abbrev keyName (B : Type u) [CompleteBooleanAlgebra B] (i : I) : Name B := check (Raw.label i)
abbrev keys (B : Type u) [CompleteBooleanAlgebra B] (I : Type u) := checkedCarrier B I

theorem same_refl (x : Name B) : Same G x x := reflexive _ _
theorem edge_move {s t : Name B} (h : In G (pair x y) f)
    (hx : Same G x s) (hy : Same G y t) : In G (pair s t) f :=
  In.move h (pair_eq.mpr ⟨hx,hy⟩) (same_refl _)

theorem edge_graph {t : I → Name B} {i : I} :
    In G (pair (keyName B i) y) (graph t) ↔ Same G y (t i) := by
  unfold In graph keyName Same
  rw [namedFamilyGraph_read _ _ Raw.label_inj]

theorem truth_keys (I : Type u) (x : Name B) :
    Truth (mem x (keys B I)) (fun M G => ∃ i : I, Has M i ∧ Same G x (keyName B i)) := by
  rw [keys,checkedCarrier_mem]
  exact Truth.someS fun i => Truth.atom (beq x (keyName B i))

theorem truth_graph (t : I → Name B) (z : Name B) :
    Truth (mem z (graph t)) (fun M G =>
      ∃ i : I, Has M i ∧ Same G z (pair (keyName B i) (t i))) := by
  change Truth (⨆ i : I, (⊤ : B) ⊓ beq z (pair (keyName B i) (t i))) _
  simp only [top_inf_eq]
  exact Truth.someS fun i => Truth.atom _

structure Access (G : Generic M B) (I : Type u) : Prop where
  named : Own M (keys B I)
  key : ∀ i : I, Has M i → Own M (keyName B i)
  range : ∀ x : Name B, Own M x →
    (In G x (keys B I) ↔ ∃ i : I, Has M i ∧ Same G x (keyName B i))
  read : ∀ f : Name B, Own M f → ∀ i : I, Has M i →
    Own M (Raw.read f i) ∧ (Reads G I f → In G (pair (keyName B i) (Raw.read f i)) f)
  array : ∀ f : Name B, Own M f → Own M (fun i : I => Raw.read f i)
  code : ∀ t : I → Name B, Own M t → Own M (graph t) ∧
    (∀ i : I, Has M i → Own M (t i)) ∧ ∀ z : Name B, Own M z →
    (In G z (graph t) ↔ ∃ i : I, Has M i ∧ Same G z (pair (keyName B i) (t i)))

theorem access (I : Type u) : ∀ᶠ M in club, ∀ G : Generic M B, Access G I := by
  have ha := diagonal fun f : Name B => own (fun i : I => Raw.read f i)
  have hc := diagonal fun t : I → Name B => (own (graph t)).and
    ((diagonalS fun i => own (t i)).and (diagonal fun z => truth_graph t z))
  filter_upwards [own (keys B I),diagonalS (fun i : I => own (keyName B i)),
    diagonal (fun x : Name B => truth_keys I x),read_values (B := B) I,ha,hc]
    with M hn hk hr he h h' G
  exact ⟨hn,hk,fun x hx => hr x hx G,fun f hf i hi =>
    ⟨(he f hf i hi).1,(he f hf i hi).2 G⟩,h,fun t ht =>
      ⟨(h' t ht).1,(h' t ht).2.1,fun z hz => (h' t ht).2.2 z hz G⟩⟩

theorem Access.mem (c : Access G I) {i : I} (hi : Has M i) : In G (keyName B i) (keys B I) :=
  (c.range _ (c.key i hi)).mpr ⟨i,hi,same_refl _⟩

theorem Maps.reads (h : Maps G (keys B I) b f) (c : Access G I) : Reads G I f := by
  refine ⟨fun i hi => ?_,fun i hi => (h _ (c.key _ hi) (c.mem hi)).2⟩
  obtain ⟨y,hy,_,e⟩ := (h _ (c.key _ hi) (c.mem hi)).1
  exact ⟨_,hy,e⟩

theorem Maps.eval (h : Maps G (keys B I) b f) (c : Access G I) (hf : Own M f)
    {i : I} (hi : Has M i) : In G (Raw.read f i) b := by
  obtain ⟨⟨y,hy,ht,he⟩,hu⟩ := h _ (c.key _ hi) (c.mem hi)
  obtain ⟨ho,hr⟩ := c.read _ hf _ hi
  exact In.move ht (hu _ hy _ ho ⟨he,hr (h.reads c)⟩) (same_refl _)

theorem Access.maps (c : Access G I) (hf : Own M f) (h : Reads G I f)
    (ht : ∀ i : I, Has M i → In G (Raw.read f i) b) : Maps G (keys B I) b f := by
  intro x hx hmem
  obtain ⟨i,hi,e⟩ := (c.range _ hx).mp hmem
  obtain ⟨hy,hr⟩ := c.read _ hf _ hi
  exact ⟨⟨_,hy,ht i hi,edge_move (hr h) (Same.symm e) (same_refl _)⟩,fun y hy' z hz he =>
    h.2 _ hi _ hy' _ hz ⟨edge_move he.1 e (same_refl _),edge_move he.2 e (same_refl _)⟩⟩

theorem Access.graph_mem (c : Access G I) (l : Laws G) (hb : Own M b)
    {t : I → Name B} (ht : Own M t) (h : ∀ i, Has M i → In G (t i) b) :
    In G (graph t) (space (keys B I) b) := by
  obtain ⟨ho,hm,hs⟩ := c.code t ht
  apply (((l.funs _ c.named _ hb).2 _ ho).2).mpr
  constructor
  · intro z hz he
    obtain ⟨i,hi,e⟩ := (hs z hz).mp he
    exact In.move (pair_product.mpr ⟨c.mem hi,h i hi⟩) (Same.symm e) (same_refl _)
  · intro x hx he
    obtain ⟨i,hi,e⟩ := (c.range _ hx).mp he
    refine ⟨⟨_,hm i hi,h i hi,edge_move (edge_graph.mpr (same_refl _))
      (Same.symm e) (same_refl _)⟩,fun y _ z _ p => ?_⟩
    exact Same.trans (edge_graph.mp (edge_move p.1 e (same_refl _)))
      (Same.symm (edge_graph.mp (edge_move p.2 e (same_refl _))))

theorem Access.recover (c : Access G I) (l : Laws G) (he : Extensional G)
    (hb : Own M b) (hf : Own M f) (h : In G f (space (keys B I) b)) :
    Same G f (graph (fun i : I => Raw.read f i)) := by
  let t (i : I) := Raw.read f i
  obtain ⟨hs,hm⟩ := (((l.funs _ c.named _ hb).2 _ hf).2).mp h
  obtain ⟨ho,_,hr⟩ := c.code t (c.array _ hf)
  apply (value_eq (hx := hf) (hy := ho)).mp
  apply he
  intro z
  refine Quotient.inductionOn z ?_
  rintro ⟨w,hw⟩
  change In G w f ↔ In G w (graph t)
  rw [hr w hw]
  constructor
  · intro ha
    obtain ⟨x,hx,y,hy,⟨hk,_⟩,e⟩ := ((l.prod _ c.named _ hb).2 w hw).mp (hs w hw ha)
    obtain ⟨i,hi,ek⟩ := (c.range _ hx).mp hk
    obtain ⟨h',ht⟩ := c.read _ hf i hi
    have e' := edge_move (In.move ha e (same_refl _)) ek (same_refl _)
    exact ⟨i,hi,Same.trans e (pair_eq.mpr ⟨ek,(hm.reads c).2 _ hi _ hy _ h'
      ⟨e',ht (hm.reads c)⟩⟩)⟩
  · rintro ⟨i,hi,e⟩
    exact In.move ((c.read _ hf i hi).2 (hm.reads c)) (Same.symm e) (same_refl _)

theorem Laws.maps (l : Laws G) (ha : Own M a) (hb : Own M b) (hf : Own M f)
    (h : In G f (space a b)) : Maps G a b f :=
  ((((l.funs _ ha _ hb).2 _ hf).2).mp h).2

theorem Access.clean_read (c : Access G I) (l : Laws G) (hb : Own M b) (hf : Own M f)
    (h : Maps G (keys B I) b f) {i : I} (hi : Has M i) :
    Same G (Raw.read (restrictGraph (keys B I) b f) i) (Raw.read f i) := by
  have ho := ((l.funs _ c.named _ hb).2 _ hf).1
  have hh := l.maps c.named hb ho (l.restrict c.named hb hf h)
  obtain ⟨hr,he⟩ := c.read _ ho _ hi
  obtain ⟨hr',he'⟩ := c.read _ hf _ hi
  exact (h.reads c).2 _ hi _ hr _ hr' ⟨(restricted.mp (he (hh.reads c))).2,he' (h.reads c)⟩

theorem read_eq (G : Generic M B) (t : I → Name B) (i : I) :
    Same G (Raw.read (graph t) i) (t i) := G.mono (graph_read _ _).ge G.top

end IU1794.Extension.Internal
end
