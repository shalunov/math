import Outer872
import Flatten872

/-!
Relations on internal sets, guarded games and the internal evaluation
of well-founded countable Boolean diagrams. Products, subsets, maps,
plays and quantifiers use the structure's membership relation throughout.
-/
namespace IU872.ZF.Ops
universe u
variable {V : Type u} {M : Ops V}
variable {S X Y : V}

namespace Model
variable (Z : M.Model)

include Z in
theorem family_of_formula (S X : V) (p : V → V → Prop)
    (hp : M.FO (fun a : V × V => p a.1 a.2)) {q : M.El S → M.El X → Prop}
    (e : ∀ s x, p s.val x.val ↔ q s x) : M.Family S X q := by
  obtain ⟨A,_,ha⟩ := Z.graph S X p hp
  exact ⟨A,fun s x => (ha _ _).trans ((and_iff_right s.property).trans
    ((and_iff_right x.property).trans (e s x)))⟩

/-- The eight relation clauses of the prior interpretation with all sorts
relativized. Any internal set or function graph may be used as an atom.
The projection over Y includes every member of Y, even when the model's
naturals or its reals differ from the metatheory's. -/
structure Closures (S : V) : Prop where
  atom : ∀ {X} {p : M.El X → Prop}, M.Internal X p → M.Family S X (fun _ => p)
  single : ∀ (X : V) (u : M.El S), M.Family S X (fun s _ => s = u)
  neg : ∀ {X} {p : M.El S → M.El X → Prop},
    M.Family S X p → M.Family S X (fun s x => ¬ p s x)
  conj : ∀ {X} {p q : M.El S → M.El X → Prop},
    M.Family S X p → M.Family S X q → M.Family S X (fun s x => p s x ∧ q s x)
  pull : ∀ {X Y} {p : M.El S → M.El Y → Prop} {f : M.El X → M.El Y},
    M.Family S Y p → M.MapInternal X Y f → M.Family S X (fun s x => p s (f x))
  proj : ∀ {X Y} {p : M.El S → M.El (Z.prod X Y) → Prop},
    M.Family S _ p → M.Family S X (fun s x => ∃ y, p s (Z.pack x y))
  fix : ∀ {X} {p : M.El S → M.El X → Prop},
    M.Family S X p → ∀ u, M.Family S X (fun _ => p u)
  forget : ∀ {X} {p : M.El S → M.El X → Prop},
    M.Family S X p → M.Family S X (fun _ x => ∃ s, p s x)

theorem closures (S : V) : Z.Closures S where
  atom := by
    rintro X p ⟨A,ha⟩
    exact Z.family_of_formula S X (fun _ x => M.E x A) (by zf_form) (fun _ x => ha.2 x)
  single := by
    intro X u
    refine Z.family_of_formula S X (fun s _ => s = u.val) (by zf_form) ?_
    exact fun _ _ => ⟨Subtype.ext,fun e => congrArg Subtype.val e⟩
  neg := by
    rintro X p ⟨A,ha⟩
    exact Z.family_of_formula S X (fun s x => ¬ M.App A s x) (by zf_form)
      (fun s x => not_congr (ha s x))
  conj := by
    rintro X p q ⟨A,ha⟩ ⟨B,hb⟩
    exact Z.family_of_formula S X (fun s x => M.App A s x ∧ M.App B s x) (by zf_form)
      (fun s x => and_congr (ha s x) (hb s x))
  pull := by
    rintro X Y p f ⟨A,ha⟩ ⟨g,hg⟩
    refine Z.family_of_formula S X
      (fun s x => ∃ y, M.E y Y ∧ M.App g x y ∧ M.App A s y) (by zf_form) ?_
    intro s x
    constructor
    · rintro ⟨y,hy,he,h⟩
      rw [← (hg.iff_app x ⟨y,hy⟩).mp he]
      exact (ha s _).mp h
    · exact fun h => ⟨_,(f x).property,hg.2 x,(ha s _).mpr h⟩
  proj := by
    rintro X Y p ⟨A,ha⟩
    refine Z.family_of_formula S X
      (fun s x => ∃ y, M.E y Y ∧ M.App A s (M.op x y)) (by zf_form) ?_
    intro s x
    exact ⟨fun ⟨y,hy,h⟩ => ⟨⟨y,hy⟩,(ha s _).mp h⟩,
      fun ⟨y,h⟩ => ⟨_,y.property,(ha s _).mpr h⟩⟩
  fix := by
    rintro X p ⟨A,ha⟩ u
    exact Z.family_of_formula S X (fun _ x => M.App A u.val x) (by zf_form) (fun _ => ha u)
  forget := by
    rintro X p ⟨A,ha⟩
    refine Z.family_of_formula S X (fun _ x => ∃ s, M.E s S ∧ M.App A s x) (by zf_form) ?_
    intro _ x
    exact ⟨fun ⟨s,hs,h⟩ => ⟨⟨s,hs⟩,(ha _ x).mp h⟩,
      fun ⟨s,h⟩ => ⟨_,s.property,(ha _ x).mpr h⟩⟩

include Z in
theorem test_or {p q : M.El X → Prop} (a : M.Internal X p) (b : M.Internal X q) :
    M.Internal X (fun x => p x ∨ q x) := by
  obtain ⟨A,ha⟩ := a
  obtain ⟨B,hb⟩ := b
  exact Z.intro_test X (fun x => M.E x A ∨ M.E x B) (by zf_form)
    (fun x => or_congr (ha.2 x) (hb.2 x))

include Z in
theorem test_image {p : M.El X → Prop} {f : M.El X → M.El Y}
    (i : M.Internal X p) (j : M.MapInternal X Y f) :
    M.Internal Y (fun y => ∃ x, p x ∧ f x = y) := by
  obtain ⟨A,ha⟩ := i
  obtain ⟨B,hb⟩ := j
  refine Z.intro_test Y (fun y => ∃ x, M.E x A ∧ M.App B x y) (by zf_form) ?_
  intro y
  exact ⟨fun ⟨x,hx,h⟩ => ⟨⟨x,ha.1 _ hx⟩,(ha.2 _).mp hx,((hb.iff_app _ y).mp h).symm⟩,
    fun ⟨x,hx,h⟩ => ⟨_,(ha.2 x).mpr hx,(hb.iff_app x y).mpr h.symm⟩⟩

theorem test_proj {p : M.El (Z.prod X Y) → Prop} (i : M.Internal _ p) :
    M.Internal X (fun x => ∃ y, p (Z.pack x y)) := by
  obtain ⟨A,ha⟩ := i
  refine Z.intro_test X (fun x => ∃ y, M.E y Y ∧ M.App A x y) (by zf_form) ?_
  intro x
  exact ⟨fun ⟨y,hy,h⟩ => ⟨⟨y,hy⟩,(ha.2 _).mp h⟩,fun ⟨y,h⟩ => ⟨_,y.property,(ha.2 _).mpr h⟩⟩

/-- Winning against every internal play for a payoff expressed on
the subtype of internal Baire streams. -/
def Wins (p : M.El (Z.space M.N M.N) → Prop) : Prop :=
  let R := M.El (Z.space M.N M.N)
  (∃ g, M.Strat false g ∧ ∀ x y z : R, M.Flattens x.val y.val z.val →
    M.Follows false g y.val x.val → p z) ∨
  (∃ g, M.Strat true g ∧ ∀ x y z : R, M.Flattens x.val y.val z.val →
    M.Follows true g x.val y.val → ¬ p z)

theorem flat_internal (ad : Z.FlatAD) {p : M.El (Z.space M.N M.N) → Prop}
    (i : M.Internal _ p) : Z.Wins p := by
  obtain ⟨A,ha⟩ := i
  rcases ad _ ha.1 with ⟨g,hg,win⟩|⟨g,hg,win⟩
  · exact .inl ⟨g,hg,fun x y z h w => (ha.2 z).mp
      (win _ x.property _ y.property _ z.property h w)⟩
  · exact .inr ⟨g,hg,fun x y z h w hp =>
      win _ x.property _ y.property _ z.property h w ((ha.2 z).mpr hp)⟩

/-- Internal guarded preimages. An internal graph suffices even for a
readout with no Borel regularity. The quantifiers include both guards. -/
def GuardAD (p : M.El X → Prop) : Prop :=
  let R := Z.space M.N M.N
  ∀ (u v : M.El R → Prop) (f : M.El R → M.El X),
    M.Internal R u → M.Internal R v → M.MapInternal R X f →
    Z.Wins (fun z => u z ∨ (v z ∧ p (f z)))

theorem guarded (ad : Z.FlatAD) {p : M.El X → Prop} (i : M.Internal X p) :
    Z.GuardAD p := by
  intro u v f hu hv hf
  exact Z.flat_internal ad (Z.test_or hu (Z.test_and hv (Z.map_pull hf i)))

/-- The additional existential tests in the local selector use one
internal witness sort. No simultaneous choice of witnesses occurs. -/
theorem guarded_proj (ad : Z.FlatAD) {p : M.El (Z.prod X Y) → Prop} (i : M.Internal _ p) :
    Z.GuardAD (fun x => ∃ y, p (Z.pack x y)) :=
  Z.guarded ad (Z.test_proj i)

theorem guarded_image (ad : Z.FlatAD) {p : M.El X → Prop} {f : M.El X → M.El Y}
    (i : M.Internal X p) (j : M.MapInternal X Y f) :
    Z.GuardAD (fun y => ∃ x, p x ∧ f x = y) :=
  Z.guarded ad (Z.test_image i j)

end Model

/-!
A Boolean diagram has node set T, child relation C, a relation B
giving the atomic members at each node, and a set J of negated nodes.
The rule is the disjunction of the node's atom with all child values,
complemented when the node belongs to J. Empty atoms at interior nodes
give ordinary union and complement codes. Internal well-foundedness is
tested only on internal subsets. The proof works without a countability
bound, in particular for diagrams indexed by the internal naturals.
-/
section Evaluation
variable (M)
def DiagramWF (T C : V) : Prop :=
  ∀ A, M.Sub A T → (∃ t, M.E t A) →
    ∃ t, M.E t A ∧ ∀ u, M.E u A → ¬ M.App C t u

def Rule (T C B J x A t : V) : Prop :=
  (M.App B t x ∨ ∃ u, M.E u T ∧ M.App C t u ∧ M.E u A) ↔ ¬ M.E t J

def PartialEval (T C B J x D A : V) : Prop :=
  M.Sub D T ∧ M.Sub A D ∧
  ∀ t, M.E t D →
    (∀ u, M.E u T → M.App C t u → M.E u D) ∧
    (M.E t A ↔ M.Rule T C B J x A t)

def DiagramValue (T C B J t x : V) : Prop :=
  ∃ A, M.PartialEval T C B J x T A ∧ M.E t A
end Evaluation

variable {T C B J x t A A' D D' : V}

private theorem rule_congr (e : ∀ u, M.E u T → M.App C t u → (M.E u A ↔ M.E u A')) :
    M.Rule T C B J x A t ↔ M.Rule T C B J x A' t := by
  unfold Rule
  exact iff_congr (or_congr Iff.rfl (exists_congr fun u =>
    and_congr_right fun hu => and_congr_right fun h => e u hu h)) Iff.rfl

namespace Model
variable (Z : M.Model)
include Z

/-- Overlap uniqueness uses an internal set of disagreements. -/
theorem eval_agree (wf : M.DiagramWF T C)
    (a : M.PartialEval T C B J x D A) (b : M.PartialEval T C B J x D' A')
    (ht : M.E t D) (ht' : M.E t D') : M.E t A ↔ M.E t A' := by
  apply Classical.byContradiction
  intro e
  obtain ⟨K,hK⟩ := Z.sep D (fun v => M.E v D' ∧ ¬ (M.E v A ↔ M.E v A')) (by zf_form)
  obtain ⟨v,hv,least⟩ := wf K (fun u hu => a.1 u ((hK _).mp hu).1)
    ⟨t,(hK _).mpr ⟨ht,ht',e⟩⟩
  obtain ⟨ha,hb,diff⟩ := (hK _).mp hv
  obtain ⟨ca,ea⟩ := a.2.2 _ ha
  obtain ⟨cb,eb⟩ := b.2.2 _ hb
  apply diff
  rw [ea,eb]
  apply rule_congr
  intro u hu child
  exact Classical.byContradiction fun ne =>
    least u ((hK _).mpr ⟨ca _ hu child,cb _ hu child,ne⟩) child

/-- Glue all partial evaluations by internal separation. The point x is
a parameter, never an external index in a union of internal sets. -/
private theorem eval_max (wf : M.DiagramWF T C) (B J x : V) :
    ∃ D A, M.PartialEval T C B J x D A ∧
      ∀ K L, M.PartialEval T C B J x K L → M.Sub K D := by
  obtain ⟨D,hd⟩ := Z.sep T
    (fun t => ∃ K L, M.PartialEval T C B J x K L ∧ M.E t K)
    (by unfold PartialEval Sub Rule; zf_form)
  obtain ⟨A,ha⟩ := Z.sep D
    (fun t => ∃ K L, M.PartialEval T C B J x K L ∧ M.E t L)
    (by unfold PartialEval Sub Rule; zf_form)
  have max (K L) (h : M.PartialEval T C B J x K L) : M.Sub K D :=
    fun t ht => (hd _).mpr ⟨h.1 _ ht,K,L,h,ht⟩
  have agree (K L) (h : M.PartialEval T C B J x K L) (t) (ht : M.E t K) :
      M.E t A ↔ M.E t L := by
    rw [ha]
    constructor
    · rintro ⟨_,K',L',h',hL'⟩
      exact (Z.eval_agree wf h' h (h'.2.1 _ hL') ht).mp hL'
    · exact fun hL => ⟨max _ _ h _ ht,K,L,h,hL⟩
  refine ⟨D,A,⟨fun t ht => ((hd _).mp ht).1,fun t ht => ((ha _).mp ht).1,?_⟩,max⟩
  intro t ht
  obtain ⟨_,K,L,h,hk⟩ := (hd _).mp ht
  obtain ⟨c,e⟩ := h.2.2 _ hk
  exact ⟨fun u hu hc => max _ _ h _ (c _ hu hc),
    (agree _ _ h _ hk).trans (e.trans (rule_congr fun u hu hc =>
      (agree _ _ h _ (c u hu hc)).symm))⟩

/-- A missing node with all children already evaluated would allow a
strict extension. The model supplies that node even for a diagram that
need not be well-founded as a relation in the metatheory. -/
theorem eval_exists (wf : M.DiagramWF T C) (B J x : V) :
    ∃ A, M.PartialEval T C B J x T A := by
  obtain ⟨D,A,h,max⟩ := Z.eval_max wf B J x
  suffices D = T from ⟨A,this ▸ h⟩
  apply Z.ext
  intro z
  refine ⟨h.1 z,?_⟩
  intro hz
  apply Classical.byContradiction
  intro bad
  obtain ⟨K,hk⟩ := Z.sep T (fun u => ¬ M.E u D) (by zf_form)
  obtain ⟨t,ht,least⟩ := wf K (fun u hu => ((hk _).mp hu).1) ⟨z,(hk _).mpr ⟨hz,bad⟩⟩
  obtain ⟨htT,htD⟩ := (hk _).mp ht
  obtain ⟨D',hd⟩ := Z.sep T (fun u => M.E u D ∨ u = t) (by zf_form)
  obtain ⟨A',ha⟩ := Z.sep D' (fun u => M.E u A ∨ (u = t ∧ M.Rule T C B J x A t))
    (by unfold Rule; zf_form)
  have ext : M.Sub D D' := fun u hu => (hd _).mpr ⟨h.1 u hu,.inl hu⟩
  have agree (u) (hu : M.E u D) : M.E u A' ↔ M.E u A := by
    rw [ha]
    exact ⟨fun q => q.2.resolve_right (fun p => htD (p.1 ▸ hu)),
      fun p => ⟨ext _ hu,.inl p⟩⟩
  have plus : M.E t D' := (hd _).mpr ⟨htT,.inr rfl⟩
  have h' : M.PartialEval T C B J x D' A' := by
    refine ⟨fun u hu => ((hd _).mp hu).1,fun u hu => ((ha _).mp hu).1,?_⟩
    intro v hv
    have prev : ∀ u, M.E u T → M.App C v u → M.E u D := by
      intro u hu c
      rcases ((hd _).mp hv).2 with e|rfl
      · exact (h.2.2 _ e).1 _ hu c
      · exact Classical.byContradiction fun e => least u ((hk _).mpr ⟨hu,e⟩) c
    refine ⟨fun u hu c => ext _ (prev _ hu c),?_⟩
    rw [rule_congr (A' := A) (fun u hu c => agree u (prev u hu c))]
    rcases ((hd _).mp hv).2 with e|rfl
    · exact (agree v e).trans (h.2.2 v e).2
    · rw [ha]
      exact ⟨fun q => (q.2.resolve_left (fun a => htD (h.2.1 _ a))).2,
        fun r => ⟨plus,.inr ⟨rfl,r⟩⟩⟩
  exact htD (max _ _ h' t plus)

theorem eval_unique (wf : M.DiagramWF T C) (a : M.PartialEval T C B J x T A)
    (b : M.PartialEval T C B J x T A') : A = A' := by
  apply Z.ext
  intro t
  exact ⟨fun h => (Z.eval_agree wf a b (a.2.1 _ h) (a.2.1 _ h)).mp h,
    fun h => (Z.eval_agree wf a b (b.2.1 _ h) (b.2.1 _ h)).mpr h⟩

theorem eval_value (wf : M.DiagramWF T C) (a : M.PartialEval T C B J x T A) :
    M.DiagramValue T C B J t x ↔ M.E t A := by
  exact ⟨fun ⟨A',b,h⟩ => Z.eval_unique wf b a ▸ h,fun h => ⟨_,a,h⟩⟩

/-- One internal set records the value of every node at every input.
No choice of evaluations indexed by the inputs is required. -/
theorem eval_diagram (wf : M.DiagramWF T C) (B J X : V) :
    ∃ H, M.Sub H (Z.prod T X) ∧
      (∀ t x, M.App H t x ↔ M.E t T ∧ M.E x X ∧ M.DiagramValue T C B J t x) ∧
      ∀ t x, M.E t T → M.E x X →
        (M.App H t x ↔ ((M.App B t x ∨ ∃ u, M.E u T ∧ M.App C t u ∧ M.App H u x) ↔
          ¬ M.E t J)) := by
  obtain ⟨H,hH,e⟩ := Z.graph T X (M.DiagramValue T C B J)
    (by unfold DiagramValue PartialEval Sub Rule; zf_form)
  refine ⟨H,hH,e,?_⟩
  intro t x ht hx
  obtain ⟨A,h⟩ := Z.eval_exists wf B J x
  have eq (u) (hu : M.E u T) : M.App H u x ↔ M.E u A :=
    (e _ _).trans ((and_iff_right hu).trans
      ((and_iff_right hx).trans (Z.eval_value wf h)))
  exact (eq _ ht).trans ((h.2.2 _ ht).2.trans (iff_congr
    (or_congr Iff.rfl (exists_congr fun u => and_congr_right fun hu =>
      and_congr_right fun _ => (eq u hu).symm)) Iff.rfl))

end Model

/-- A predicate given by an internally well-founded diagram. For a
Borel code one can take T ⊆ ω and B a family of basic opens. The
evaluation lemma is uniform in the atom relation. -/
def ByDiagram (M : Ops V) (X : V) (p : M.El X → Prop) : Prop :=
  ∃ T C B J t, M.DiagramWF T C ∧ M.E t T ∧
    ∀ x : M.El X, M.DiagramValue T C B J t x.val ↔ p x

namespace Model
variable (Z : M.Model)

include Z in
theorem diagram_test {p : M.El X → Prop} (d : M.ByDiagram X p) : M.Internal X p := by
  obtain ⟨T,C,B,J,t,wf,ht,e⟩ := d
  obtain ⟨H,_,h,_⟩ := Z.eval_diagram wf B J X
  refine Z.intro_test X (M.App H t) (by zf_form) ?_
  intro x
  exact (h _ _).trans ((and_iff_right ht).trans
    ((and_iff_right x.property).trans (e x)))

/-- Graph coding asks for correctness at all internal inputs and
outputs. Existence of the function as a model set is proved here. -/
theorem diagram_map {f : M.El X → M.El Y}
    {p : M.El (Z.prod X Y) → Prop} (d : M.ByDiagram _ p)
    (spec : ∀ x y, p (Z.pack x y) ↔ y = f x) : M.MapInternal X Y f := by
  obtain ⟨A,h⟩ := Z.diagram_test d
  have e (x : M.El X) (y : M.El Y) : M.App A x.val y.val ↔ y = f x :=
    (h.2 (Z.pack x y)).trans (spec x y)
  refine ⟨A,⟨fun a ha => Z.prod_iff.mp (h.1 _ ha),?_⟩,fun x => (e x _).mpr rfl⟩
  intro u hu
  let x : M.El X := ⟨u,hu⟩
  refine ⟨_,(f x).property,(e x _).mpr rfl,?_⟩
  intro z hz
  have hZ : M.E z Y := (Z.op_mem.mp (h.1 _ hz)).2
  exact congrArg Subtype.val ((e x ⟨z,hZ⟩).mp hz)

/-- Guarded determinacy for two internally well-founded guard codes,
an internally well-founded graph code, and any internal target set. -/
theorem diagram_guarded (ad : Z.FlatAD) {p : M.El X → Prop} (i : M.Internal X p)
    {u v : M.El (Z.space M.N M.N) → Prop}
    {f : M.El (Z.space M.N M.N) → M.El X}
    {g : M.El (Z.prod (Z.space M.N M.N) X) → Prop}
    (du : M.ByDiagram _ u) (dv : M.ByDiagram _ v) (dg : M.ByDiagram _ g)
    (spec : ∀ x y, g (Z.pack x y) ↔ y = f x) :
    Z.Wins (fun z => u z ∨ (v z ∧ p (f z))) :=
  Z.guarded ad i u v f (Z.diagram_test du) (Z.diagram_test dv) (Z.diagram_map dg spec)

end Model
end IU872.ZF.Ops
