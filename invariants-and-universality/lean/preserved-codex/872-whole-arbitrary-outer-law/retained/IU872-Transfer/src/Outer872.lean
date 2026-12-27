import GraphBase872

/-!
The arbitrary outer quantifier, ordered product and Rudin–Keisler tests.

A law is a set in the model. Its trace on the subtype of the carrier is
queried only on predicates represented by sets of the model. A test family
must have one code for the whole family. Ordered products and pushforwards
are constructed by first-order separation on internal powersets.
-/
namespace IU872.ZF.Ops
universe u
variable {V : Type u} (M : Ops V)

/-- The object-language ultrafilter axioms on the full internal powerset. -/
structure Ultra (S U : V) : Prop where
  typed : ∀ A, M.E A U → M.Sub A S
  unit : M.E S U
  proper : ∀ A, M.E A U → ∃ x, M.E x A
  meet : ∀ A B, M.E A U → M.E B U →
    ∃ C, M.E C U ∧ ∀ x, M.E x C ↔ M.E x A ∧ M.E x B
  mono : ∀ A B, M.Sub B S → M.Sub A B → M.E A U → M.E B U
  decide : ∀ A, M.Sub A S → M.E A U ∨
    ∃ B, M.E B U ∧ ∀ x, M.E x B ↔ M.E x S ∧ ¬ M.E x A

def Mass (S U : V) (p : M.El S → Prop) : Prop :=
  ∃ A, M.E A U ∧ M.Rep S p A

/-- A single code for a relation, with first coordinate in S. -/
def Family (S X : V) (p : M.El S → M.El X → Prop) : Prop :=
  ∃ B, ∀ s x, M.App B s.val x.val ↔ p s x

/-- The interpreted algebra of tests has the same quantifiers as IsUltra,
with the parameter sort ranging over arbitrary internal sets. -/
structure TraceUltra (S : V) (F : (M.El S → Prop) → Prop) : Prop where
  unit : F (fun _ => True)
  proper : ¬ F (fun _ => False)
  meet : ∀ p q, M.Internal S p → M.Internal S q → F p → F q → F (fun s => p s ∧ q s)
  mono : ∀ p q, M.Internal S p → M.Internal S q → (∀ s, p s → q s) → F p → F q
  decide : ∀ p, M.Internal S p → F p ∨ F (fun s => ¬ p s)
  trace : ∀ X p, M.Family S X p → M.Internal X (fun x => F (fun s => p s x))

variable {M} {S X Y U W A B C : V}

theorem Model.mass_rep (h : M.Model) {p : M.El S → Prop} (r : M.Rep S p A) :
    M.Mass S U p ↔ M.E A U := by
  refine ⟨?_,fun e => ⟨A,e,r⟩⟩
  rintro ⟨B,e,b⟩
  exact b.unique r h ▸ e

theorem Model.intro_test (h : M.Model) (S : V) (p : V → Prop) (hp : M.FO p)
    {q : M.El S → Prop} (e : ∀ x : M.El S, p x.val ↔ q x) :
    M.Internal S q := by
  obtain ⟨A,hA⟩ := h.sep S p hp
  exact ⟨A,fun z ez => ((hA z).mp ez).1,fun z =>
    (hA z.val).trans ((and_iff_right z.property).trans (e z))⟩

theorem rep_test {p : V → Prop} {q : M.El S → Prop}
    (e : ∀ x : M.El S, p x.val ↔ q x) :
    M.Rep S q A ↔ ∀ x, M.E x A ↔ M.E x S ∧ p x := by
  constructor
  · intro r x
    exact ⟨fun a => ⟨r.1 x a, (e ⟨x,r.1 x a⟩).mpr ((r.2 ⟨x,r.1 x a⟩).mp a)⟩,
      fun a => (r.2 ⟨x,a.1⟩).mpr ((e ⟨x,a.1⟩).mp a.2)⟩
  · intro h
    exact ⟨fun z ez => ((h z).mp ez).1,fun z =>
      (h z.val).trans ((and_iff_right z.property).trans (e z))⟩

theorem mass_test {p : V → Prop} {q : M.El S → Prop}
    (e : ∀ x : M.El S, p x.val ↔ q x) :
    M.Mass S U q ↔ ∃ A, M.E A U ∧ ∀ x, M.E x A ↔ M.E x S ∧ p x :=
  exists_congr fun _ => and_congr_right fun _ => rep_test e

theorem Model.mass_trace (h : M.Model) (U : V)
    {p : M.El S → M.El X → Prop} (cp : M.Family S X p) :
    M.Internal X (fun x => M.Mass S U (fun s => p s x)) := by
  obtain ⟨B,hB⟩ := cp
  refine h.intro_test X (fun x => ∃ A, M.E A U ∧
    ∀ s, M.E s A ↔ M.E s S ∧ M.App B s x) (by unfold App op; zf_form) ?_
  intro x
  exact (mass_test (p := fun s => M.App B s x.val) (fun s => hB s x)).symm

theorem Model.mass_ultra (h : M.Model) (hu : M.Ultra S U) :
    M.TraceUltra S (M.Mass S U) where
  unit := ⟨S,hu.unit,fun _ e => e,fun x => iff_true_intro x.property⟩
  proper := by
    rintro ⟨A,e,r⟩
    obtain ⟨x,hx⟩ := hu.proper A e
    exact (r.2 ⟨x,r.1 x hx⟩).mp hx
  meet := by
    rintro p q _ _ ⟨A,a,r⟩ ⟨B,b,t⟩
    obtain ⟨C,c,u⟩ := hu.meet A B a b
    exact ⟨C,c,hu.typed C c,fun x => (u x.val).trans (and_congr (r.2 x) (t.2 x))⟩
  mono := by
    rintro p q _ ⟨B,t⟩ i ⟨A,a,r⟩
    refine ⟨B,hu.mono A B t.1 ?_ a,t⟩
    intro s e
    let x : M.El S := ⟨s,r.1 s e⟩
    exact (t.2 x).mpr (i x ((r.2 x).mp e))
  decide := by
    rintro p ⟨A,r⟩
    rcases hu.decide A r.1 with a | ⟨B,b,c⟩
    · exact Or.inl ⟨A,a,r⟩
    · exact Or.inr ⟨B,b,hu.typed B b,fun s =>
        (c s.val).trans ((and_iff_right s.property).trans (not_congr (r.2 s)))⟩
  trace := fun _ _ => h.mass_trace U

/-- Reflection back to actual sets. No external ultrafilter extension occurs. -/
theorem Model.ultra_iff (h : M.Model) :
    M.Ultra S U ↔ M.Sub U (M.pow S) ∧ M.TraceUltra S (M.Mass S U) := by
  refine ⟨fun hu => ⟨fun A a => h.pow.mpr (hu.typed A a),h.mass_ultra hu⟩,?_⟩
  rintro ⟨typed,t⟩
  have ty : ∀ A, M.E A U → M.Sub A S := fun A a => h.pow.mp (typed A a)
  have rep : ∀ A, M.Sub A S → M.Rep S (fun x => M.E x.val A) A :=
    fun _ e => ⟨e,fun _ => Iff.rfl⟩
  refine ⟨ty, (h.mass_rep (A := S) ⟨fun _ e => e,fun x => iff_true_intro x.property⟩).mp t.unit,
    ?_,?_,?_,?_⟩
  · intro A a
    apply Classical.byContradiction
    intro bad
    exact t.proper ⟨A,a,ty A a,fun x => iff_false_intro (fun e => bad ⟨x.val,e⟩)⟩
  · intro A B a b
    have r := rep A (ty A a)
    have s := rep B (ty B b)
    obtain ⟨C,c,w⟩ := t.meet _ _ ⟨A,r⟩ ⟨B,s⟩ ⟨A,a,r⟩ ⟨B,b,s⟩
    refine ⟨C,c,fun x => ?_⟩
    exact ⟨fun e => (w.2 ⟨x,w.1 x e⟩).mp e,fun e => (w.2 ⟨x,r.1 x e.1⟩).mpr e⟩
  · intro A B b i a
    have r := rep A (ty A a)
    have s := rep B b
    exact (h.mass_rep s).mp (t.mono _ _ ⟨A,r⟩ ⟨B,s⟩ (fun x => i x.val) ⟨A,a,r⟩)
  · intro A a
    have r := rep A a
    exact (t.decide _ ⟨A,r⟩).imp (h.mass_rep r).mp
      (mass_test (p := fun x => ¬M.E x A) (fun _ => Iff.rfl)).mp

/-- Inverse-image membership, written in the first-order language. -/
def InverseMass (M : Ops V) (S U g B : V) : Prop :=
  ∃ A, M.E A U ∧ ∀ s, M.E s A ↔ M.E s S ∧ ∃ x, M.E x B ∧ M.App g s x

def Push (M : Ops V) (S X U g W : V) : Prop :=
  ∀ B, M.E B W ↔ M.Sub B X ∧ M.InverseMass S U g B

/-- The source S carries U. The target X carries W. -/
def RK (M : Ops V) (S X U W : V) : Prop :=
  ∃ g, M.IsFun g S X ∧ M.Push S X U g W

theorem Model.push_exists (h : M.Model) (S X U g : V) :
    ∃ W, M.Push S X U g W := by
  obtain ⟨W,e⟩ := h.sep (M.pow X) (M.InverseMass S U g)
    (by unfold InverseMass App op; zf_form)
  exact ⟨W,fun B => (e B).trans (and_congr_left fun _ => h.pow)⟩

variable {g : V} {f : M.El S → M.El X} {p : M.El X → Prop}

theorem MapRep.inverse_iff (gf : M.MapRep S X f g) (r : M.Rep X p B) (s : M.El S) :
    (∃ x, M.E x B ∧ M.App g s.val x) ↔ p (f s) := by
  constructor
  · rintro ⟨x,hx,e⟩
    let y : M.El X := ⟨x,r.1 x hx⟩
    exact ((gf.iff_app s y).mp e) ▸ ((r.2 y).mp hx)
  · exact fun e => ⟨(f s).val,(r.2 (f s)).mpr e,gf.2 s⟩

theorem Model.map_pull (h : M.Model) (cf : M.MapInternal S X f) (cp : M.Internal X p) :
    M.Internal S (fun s => p (f s)) := by
  obtain ⟨g,gf⟩ := cf
  obtain ⟨B,r⟩ := cp
  exact h.intro_test S (fun s => ∃ x, M.E x B ∧ M.App g s x)
    (by unfold App op; zf_form) (gf.inverse_iff r)

theorem MapRep.inverse_mass (gf : M.MapRep S X f g) (r : M.Rep X p B) :
    M.Mass S U (fun s => p (f s)) ↔ M.InverseMass S U g B :=
  mass_test (p := fun s => ∃ x, M.E x B ∧ M.App g s x) (gf.inverse_iff r)

/-- Per-graph equality, including every internally coded target test. -/
theorem Model.push_iff (h : M.Model) (tw : M.Sub W (M.pow X)) (gf : M.MapRep S X f g) :
    M.Push S X U g W ↔
      ∀ p, M.Internal X p → (M.Mass S U (fun s => p (f s)) ↔ M.Mass X W p) := by
  constructor
  · rintro hp p ⟨B,r⟩
    exact (gf.inverse_mass r).trans (((hp B).trans (and_iff_right r.1)).symm.trans
      (h.mass_rep r).symm)
  · intro hp B
    have e (b : M.Sub B X) : M.E B W ↔ M.InverseMass S U g B := by
      have r : M.Rep X (fun x => M.E x.val B) B := ⟨b,fun _ => Iff.rfl⟩
      exact (h.mass_rep r).symm.trans ((hp _ ⟨B,r⟩).symm.trans (gf.inverse_mass r))
    exact ⟨fun m => ⟨h.pow.mp (tw B m),(e (h.pow.mp (tw B m))).mp m⟩,
      fun t => (e t.1).mpr t.2⟩

theorem Model.rk_iff (h : M.Model) (tw : M.Sub W (M.pow X)) :
    M.RK S X U W ↔ ∃ f, M.MapInternal S X f ∧
      ∀ p, M.Internal X p → (M.Mass S U (fun s => p (f s)) ↔ M.Mass X W p) := by
  constructor
  · rintro ⟨g,u,v⟩
    exact ⟨u.eval,⟨g,u.rep⟩,(h.push_iff tw u.rep).mp v⟩
  · rintro ⟨f,⟨g,gf⟩,v⟩
    exact ⟨g,gf.1,(h.push_iff tw gf).mpr v⟩

theorem Model.test_and (h : M.Model) {p q : M.El S → Prop}
    (a : M.Internal S p) (b : M.Internal S q) :
    M.Internal S (fun s => p s ∧ q s) := by
  obtain ⟨A,r⟩ := a
  obtain ⟨B,t⟩ := b
  exact h.intro_test S (fun x => M.E x A ∧ M.E x B) (by zf_form)
    (fun x => and_congr (r.2 x) (t.2 x))

theorem Model.test_not (h : M.Model) {p : M.El S → Prop} (a : M.Internal S p) :
    M.Internal S (fun s => ¬ p s) := by
  obtain ⟨A,r⟩ := a
  exact h.intro_test S (fun x => ¬ M.E x A) (by zf_form) (fun x => not_congr (r.2 x))

theorem Model.test_section (h : M.Model) {p : M.El S → M.El X → Prop}
    (a : M.Family S X p) (x : M.El X) :
    M.Internal S (fun s => p s x) := by
  obtain ⟨A,r⟩ := a
  exact h.intro_test S (fun s => M.App A s x.val) (by zf_form) (fun s => r s x)

theorem Model.test_congr (h : M.Model) {F G : (M.El S → Prop) → Prop}
    (a : M.TraceUltra S F) (e : ∀ p, M.Internal S p → (F p ↔ G p)) :
    M.TraceUltra S G where
  unit := (e _ ⟨S,fun _ v => v,fun x => iff_true_intro x.property⟩).mp a.unit
  proper := fun bad => a.proper ((e _ ⟨M.zero,fun _ v => False.elim (h.empty v),
    fun _ => iff_false_intro h.empty⟩).mpr bad)
  meet := fun p q i j fp fq =>
    (e _ (h.test_and i j)).mp (a.meet p q i j ((e p i).mpr fp) ((e q j).mpr fq))
  mono := fun p q i j u fp => (e q j).mp (a.mono p q i j u ((e p i).mpr fp))
  decide := fun p i => (a.decide p i).imp (e p i).mp (e _ (h.test_not i)).mp
  trace := by
    intro X p i
    have eq : (fun x => F (fun s => p s x)) = (fun x => G (fun s => p s x)) :=
      funext fun x => propext (e _ (h.test_section i x))
    exact eq ▸ (a.trace X p i)

/-- Conversely, evaluating the trace on the universal membership relation
recovers the internal law, uniquely up to equality of sets. -/
theorem Model.recover_ultra (h : M.Model) {F : (M.El S → Prop) → Prop}
    (a : M.TraceUltra S F) :
    ∃ U, M.Ultra S U ∧ (∀ p, M.Internal S p → (F p ↔ M.Mass S U p)) ∧
      ∀ W, M.Ultra S W → (∀ p, M.Internal S p → (F p ↔ M.Mass S W p)) → W = U := by
  obtain ⟨B,_,e⟩ := h.graph S (M.pow S) (fun s x => M.E s x) (by zf_form)
  obtain ⟨U,u⟩ := a.trace (M.pow S) (fun s x => M.E s.val x.val)
    ⟨B,fun s x => (e s.val x.val).trans ((and_iff_right s.property).trans
      (and_iff_right x.property))⟩
  have eq (p) (i : M.Internal S p) : F p ↔ M.Mass S U p := by
    obtain ⟨A,r⟩ := i
    have t := u.2 ⟨A,h.pow.mpr r.1⟩
    have j : (fun s : M.El S => M.E s.val A) = p := funext fun s => propext (r.2 s)
    change M.E A U ↔ F (fun s => M.E s.val A) at t
    rw [j] at t
    exact t.symm.trans (h.mass_rep r).symm
  refine ⟨U,h.ultra_iff.mpr ⟨u.1,h.test_congr a eq⟩,eq,?_⟩
  intro W w c
  apply h.ext
  intro A
  have d (i : M.Sub A S) : M.E A W ↔ M.E A U := by
    have r : M.Rep S (fun s => M.E s.val A) A := ⟨i,fun _ => Iff.rfl⟩
    exact (h.mass_rep r).symm.trans ((c _ ⟨A,r⟩).symm.trans (u.2 ⟨A,h.pow.mpr i⟩).symm)
  exact ⟨fun m => (d (w.typed A m)).mp m,fun m => (d (h.pow.mp (u.1 A m))).mpr m⟩

namespace Model
variable (h : M.Model)

def pack (s : M.El S) (x : M.El X) : M.El (h.prod S X) :=
  ⟨M.op s.val x.val,h.op_mem.mpr ⟨s.property,x.property⟩⟩

def TensorMass (S X U W : V) (p : M.El (h.prod S X) → Prop) :=
  M.Mass S U (fun s => M.Mass X W (fun x => p (h.pack s x)))

def Tensor (S X U W T : V) :=
  ∀ B, M.E B T ↔ M.Sub B (h.prod S X) ∧
    ∃ A, M.E A U ∧ ∀ s, M.E s A ↔ M.E s S ∧
      ∃ C, M.E C W ∧ ∀ x, M.E x C ↔ M.E x X ∧ M.App B s x

/-- The section predicate exists uniformly on S, with no choice of section codes. -/
theorem sections (W : V) {p : M.El (h.prod S X) → Prop} (cp : M.Internal _ p) :
    M.Internal S (fun s => M.Mass X W (fun x => p (h.pack s x))) := by
  obtain ⟨B,r⟩ := cp
  refine h.intro_test S (fun s => ∃ C, M.E C W ∧
    ∀ x, M.E x C ↔ M.E x X ∧ M.App B s x) (by zf_form) ?_
  intro s
  exact (mass_test (p := fun x => M.App B s.val x) (fun x => r.2 (h.pack s x))).symm

theorem inner_section {p : M.El (h.prod S X) → Prop} (cp : M.Internal _ p) (s : M.El S) :
    M.Internal X (fun x => p (h.pack s x)) := by
  obtain ⟨B,r⟩ := cp
  exact h.intro_test X (fun x => M.App B s.val x) (by zf_form)
    (fun x => r.2 (h.pack s x))

/-- All represented families admit a single trace under the ordered product. -/
theorem tensor_trace (U W : V) {p : M.El (h.prod S X) → M.El Y → Prop}
    (cp : M.Family _ _ p) :
    M.Internal Y (fun y => h.TensorMass S X U W (fun z => p z y)) := by
  obtain ⟨B,r⟩ := cp
  refine h.intro_test Y (fun y => ∃ A, M.E A U ∧ ∀ s, M.E s A ↔ M.E s S ∧
    ∃ C, M.E C W ∧ ∀ x, M.E x C ↔ M.E x X ∧ M.App B (M.op s x) y) (by zf_form) ?_
  intro y
  refine (mass_test (p := fun s => ∃ C, M.E C W ∧
    ∀ x, M.E x C ↔ M.E x X ∧ M.App B (M.op s x) y.val) ?_).symm
  intro s
  exact (mass_test (p := fun x => M.App B (M.op s.val x) y.val)
    (fun x => r (h.pack s x) y)).symm

variable {T E : V}

theorem tensor_mass (t : h.Tensor S X U W T) {p : M.El (h.prod S X) → Prop}
    (i : M.Internal _ p) :
    M.Mass (h.prod S X) T p ↔ h.TensorMass S X U W p := by
  obtain ⟨B,r⟩ := i
  refine (h.mass_rep r).trans (((t B).trans (and_iff_right r.1)).trans ?_)
  refine (mass_test (p := fun s => ∃ C, M.E C W ∧
    ∀ x, M.E x C ↔ M.E x X ∧ M.App B s x) ?_).symm
  intro s
  exact (mass_test (p := fun x => M.App B s.val x) (fun x => r.2 (h.pack s x))).symm

theorem tensor_rk_iff (t : h.Tensor S X U W T) (te : M.Sub E (M.pow Y)) :
    M.RK (h.prod S X) Y T E ↔ ∃ f, M.MapInternal (h.prod S X) Y f ∧
      ∀ p, M.Internal Y p → (M.Mass S U (fun s => M.Mass X W (fun x =>
        p (f (h.pack s x)))) ↔ M.Mass Y E p) := by
  rw [h.rk_iff te]
  exact exists_congr fun _ => and_congr_right fun cf => forall_congr' fun _ =>
    forall_congr' fun cp => iff_congr (h.tensor_mass t (h.map_pull cf cp)) Iff.rfl

theorem tensor_ultra (u : M.Ultra S U) (w : M.Ultra X W) :
    M.TraceUltra (h.prod S X) (h.TensorMass S X U W) := by
  have a := h.mass_ultra u
  have b := h.mass_ultra w
  have tr : M.Internal S (fun _ => True) := ⟨S,fun _ v => v,fun x => iff_true_intro x.property⟩
  have fa : M.Internal S (fun _ => False) :=
    ⟨M.zero,fun _ v => False.elim (h.empty v),fun _ => iff_false_intro h.empty⟩
  have top : M.Internal (h.prod S X) (fun _ => True) :=
    ⟨_,fun _ v => v,fun x => iff_true_intro x.property⟩
  have bot : M.Internal (h.prod S X) (fun _ => False) :=
    ⟨M.zero,fun _ v => False.elim (h.empty v),fun _ => iff_false_intro h.empty⟩
  constructor
  · exact a.mono _ _ tr (h.sections W top) (fun _ _ => b.unit) a.unit
  · exact fun v => a.proper (a.mono _ _ (h.sections W bot) fa (fun _ => b.proper) v)
  · intro p q i j t v
    have l := h.sections W i
    have r := h.sections W j
    exact a.mono _ _ (h.test_and l r) (h.sections W (h.test_and i j))
      (fun s c => b.meet _ _ (h.inner_section i s) (h.inner_section j s) c.1 c.2)
      (a.meet _ _ l r t v)
  · intro p q i j k t
    exact a.mono _ _ (h.sections W i) (h.sections W j)
      (fun s => b.mono _ _ (h.inner_section i s) (h.inner_section j s)
        (fun x => k (h.pack s x))) t
  · intro p i
    have l := h.sections W i
    exact (a.decide _ l).imp_right (a.mono _ _ (h.test_not l) (h.sections W (h.test_not i))
      (fun s e => (b.decide _ (h.inner_section i s)).resolve_left e))
  · exact fun _ _ => h.tensor_trace U W

/-- Construct the unique ordered product by separation on the internal powerset. -/
theorem tensor_exists (S X U W : V) :
    ∃ T, h.Tensor S X U W T ∧ ∀ T', h.Tensor S X U W T' → T' = T := by
  obtain ⟨T,e⟩ := h.sep (M.pow (h.prod S X)) (fun B =>
    ∃ A, M.E A U ∧ ∀ s, M.E s A ↔ M.E s S ∧
      ∃ C, M.E C W ∧ ∀ x, M.E x C ↔ M.E x X ∧ M.App B s x) (by zf_form)
  have t : h.Tensor S X U W T := fun B => (e B).trans (and_congr_left fun _ => h.pow)
  exact ⟨T,t,fun _ t' => h.ext fun B => (t' B).trans (t B).symm⟩

theorem tensor_object (t : h.Tensor S X U W T) (u : M.Ultra S U) (w : M.Ultra X W) :
    M.Ultra (h.prod S X) T := by
  apply h.ultra_iff.mpr
  exact ⟨fun B m => h.pow.mpr (((t B).mp m).1),
    h.test_congr (h.tensor_ultra u w) (fun _ i => (h.tensor_mass t i).symm)⟩

end Model
end IU872.ZF.Ops
