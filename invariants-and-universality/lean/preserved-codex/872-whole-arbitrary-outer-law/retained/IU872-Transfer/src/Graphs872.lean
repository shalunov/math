import GraphBase872

/-!
Quantifier transport along internal surjections. X and Y are the code
sets in the structure, D and F the represented objects. For matching,
these are whole arrays, so a lift of one array is one internal X or Y
element. No metatheoretic sequence of coordinate lifts is used.
-/
namespace IU872.ZF.Ops
universe u
variable {V : Type u} {M : Ops V}
variable {X Y D F q r S : V} (Z : M.Model)
variable (Q : M.Cover q X D) (R : M.Cover r Y F)

include Z in
/-- Any internal subset is a permitted test and conversely.
This tests a predicate on all representatives. -/
theorem test_iff (p : M.El D → Prop) :
    M.Internal X (fun x => p (Q.1.eval x)) ↔ M.Internal D p := by
  constructor
  · rintro ⟨A,ha⟩
    obtain ⟨B,hb⟩ := Z.sep D (fun d => ∃ x, M.E x A ∧ M.App q x d) (by zf_form)
    refine ⟨B,fun d hd => ((hb d).mp hd).1,?_⟩
    intro d
    rw [hb]
    constructor
    · rintro ⟨_,x,hx,hxd⟩
      let u : M.El X := ⟨x,ha.1 _ hx⟩
      rw [(Q.1.rep.iff_app u d).mp hxd]
      exact (ha.2 u).mp hx
    · intro hd
      obtain ⟨u,hu⟩ := Q.onto d
      exact ⟨d.property, u.val, (ha.2 u).mpr ((congrArg p hu.symm).mp hd), (Q.1.rep.iff_app u d).mpr hu.symm⟩
  · rintro ⟨B,hb⟩
    obtain ⟨A,ha⟩ := Z.sep X (fun x => ∃ d, M.E d B ∧ M.App q x d) (by zf_form)
    refine ⟨A,fun x hx => ((ha x).mp hx).1,?_⟩
    intro x
    rw [ha]
    constructor
    · rintro ⟨_,d,hd,hxd⟩
      let u : M.El D := ⟨d,hb.1 _ hd⟩
      have e := (Q.1.rep.iff_app x u).mp hxd
      exact e ▸ (hb.2 u).mp hd
    · intro hx
      exact ⟨x.property,_,(hb.2 _).mpr hx,Q.1.rep.2 x⟩

include Z in
/-- Every saturated code descends, with uniqueness of the actual internal
set, independently of choices of representatives. -/
theorem tests_exact (P : M.El X → Prop) :
    (M.Internal X P ∧ ∀ x y, Q.1.eval x = Q.1.eval y → (P x ↔ P y)) ↔
    ∃ A, M.Sub A D ∧ (∀ x, P x ↔ M.E (Q.1.eval x).val A) ∧
      ∀ B, M.Sub B D → (∀ x, P x ↔ M.E (Q.1.eval x).val B) → B = A := by
  constructor
  · rintro ⟨hi,hs⟩
    let p (d : M.El D) := ∃ x, Q.1.eval x = d ∧ P x
    have e (x) : P x ↔ p (Q.1.eval x) :=
      ⟨fun hx => ⟨x,rfl,hx⟩,fun ⟨y,he,hy⟩ => (hs _ _ he).mp hy⟩
    have ep : P = fun x => p (Q.1.eval x) := funext fun x => propext (e x)
    obtain ⟨A,ha⟩ := (test_iff Z Q p).mp (ep ▸ hi)
    refine ⟨A,ha.1,fun x => (e x).trans (ha.2 _).symm,?_⟩
    intro B hb he
    refine Rep.unique (A := B) ⟨hb,?_⟩ ha Z
    intro d
    obtain ⟨x,rfl⟩ := Q.onto d
    exact (he x).symm.trans (e x)
  · rintro ⟨A,ha,he,_⟩
    let p (d : M.El D) := M.E d.val A
    have ep : P = fun x => p (Q.1.eval x) := funext fun x => propext (he x)
    rw [ep]
    refine ⟨(test_iff Z Q p).mpr ⟨A,ha,fun _ => Iff.rfl⟩,?_⟩
    intro x y e
    exact Iff.of_eq (congrArg p e)

/-- A relation R on raw codes must itself be internal. -/
def Relation (M : Ops V) (X Y : V) (P : M.El X → M.El Y → Prop) :=
  ∃ B, (∀ z, M.E z B → ∃ x y, M.E x X ∧ M.E y Y ∧ z = M.op x y) ∧
    ∀ (x : M.El X) (y : M.El Y), M.App B x.val y.val ↔ P x y

def CodeGraph (f : M.El D → M.El F) :=
  M.Relation X Y (fun x y => R.1.eval y = f (Q.1.eval x))

include Z in
/-- Both directions are internal separation on actual products. The
left side sees all raw input and output representatives. -/
theorem graph_iff (f : M.El D → M.El F) :
    CodeGraph Q R f ↔ M.MapInternal D F f := by
  constructor
  · rintro ⟨B,_,hb⟩
    let t (d e : V) := ∃ x y, M.App q x d ∧ M.App r y e ∧ M.App B x y
    have ht (d : M.El D) (e : M.El F) : t d.val e.val ↔ e = f d := by
      constructor
      · rintro ⟨x,y,hx,hy,hxy⟩
        let a : M.El X := ⟨x,(Z.app_mem Q.1 hx).1⟩
        let b : M.El Y := ⟨y,(Z.app_mem R.1 hy).1⟩
        rw [(Q.1.rep.iff_app a d).mp hx,(R.1.rep.iff_app b e).mp hy]
        exact (hb a b).mp hxy
      · rintro rfl
        obtain ⟨a,ha⟩ := Q.onto d
        obtain ⟨b,hb'⟩ := R.onto (f d)
        exact ⟨_,_,(Q.1.rep.iff_app a d).mpr ha.symm,
          (R.1.rep.iff_app b _).mpr hb'.symm,(hb a b).mpr (hb'.trans (congrArg f ha.symm))⟩
    have total : ∀ d, M.E d D → ∃ e, M.E e F ∧ t d e ∧ ∀ k, M.E k F → t d k → k = e := by
      intro d hd
      let a : M.El D := ⟨d,hd⟩
      exact ⟨_,(f a).property,(ht a _).mpr rfl,
        fun k hk h => congrArg Subtype.val ((ht a ⟨k,hk⟩).mp h)⟩
    obtain ⟨g,hg,he⟩ := Z.function D F t (by unfold t; zf_form) total
    exact ⟨g,hg,fun x => (he _ _).mpr ⟨x.property,(f x).property,(ht x _).mpr rfl⟩⟩
  · rintro ⟨g,hg⟩
    let t (x y : V) := ∃ d e, M.App q x d ∧ M.App r y e ∧ M.App g d e
    obtain ⟨B,hB,hb⟩ := Z.graph X Y t (by unfold t; zf_form)
    refine ⟨B,fun z hz => Z.prod_iff.mp (hB z hz),?_⟩
    intro x y
    rw [hb]
    constructor
    · rintro ⟨_,_,d,e,hx,hy,hde⟩
      obtain rfl := Z.app_unique Q.1 hx (Q.1.rep.2 x)
      obtain rfl := Z.app_unique R.1 hy (R.1.rep.2 y)
      exact (hg.iff_app _ _).mp hde
    · intro he
      exact ⟨x.property,y.property,_,_,Q.1.rep.2 x,R.1.rep.2 y,(hg.iff_app _ _).mpr he⟩

/-- Pointwise functionality and saturation in both variables. -/
def Descent (P : M.El X → M.El Y → Prop) :=
  ∀ d : M.El D, ∃ e : M.El F, ∀ x y, Q.1.eval x = d → (P x y ↔ R.1.eval y = e)

/-- Characterization of a raw relation by the internal graph it represents. -/
def Presents (P : M.El X → M.El Y → Prop) (g : V) :=
  M.IsFun g D F ∧ ∀ x y, P x y ↔ M.App g (Q.1.eval x).val (R.1.eval y).val

include Z in
/-- The quantified output is a unique set of ordered pairs in the model.
For the input S × D use the product cover below. -/
theorem graphs_exact (P : M.El X → M.El Y → Prop) :
    (M.Relation X Y P ∧ Descent Q R P) ↔
    ∃ g, Presents Q R P g ∧ ∀ h, Presents Q R P h → h = g := by
  constructor
  · rintro ⟨hi,hd⟩
    let f (d : M.El D) := (hd d).choose
    have e (x y) : P x y ↔ R.1.eval y = f (Q.1.eval x) :=
      (hd _).choose_spec x y rfl
    have eq : P = fun x y => R.1.eval y = f (Q.1.eval x) :=
      funext fun x => funext fun y => propext (e x y)
    have code : CodeGraph Q R f := by
      unfold CodeGraph
      rw [← eq]
      exact hi
    obtain ⟨g,hg⟩ := (graph_iff Z Q R f).mp code
    have pg : Presents Q R P g :=
      ⟨hg.1,fun x y => (e x y).trans (hg.iff_app _ _).symm⟩
    refine ⟨g,pg,?_⟩
    intro h ph
    apply Z.fun_ext ph.1 hg.1
    intro d hD k hk
    let a : M.El D := ⟨d,hD⟩
    let b : M.El F := ⟨k,(Z.app_mem ph.1 hk).2⟩
    obtain ⟨x,hx⟩ := Q.onto a
    obtain ⟨y,hy⟩ := R.onto b
    have eh := (ph.2 x y).symm.trans (pg.2 x y)
    rw [hx,hy] at eh
    exact eh.mp hk
  · rintro ⟨g,⟨hg,he⟩,_⟩
    have e (x y) : P x y ↔ R.1.eval y = hg.eval (Q.1.eval x) :=
      (he x y).trans (hg.rep.iff_app _ _)
    have eq : P = fun x y => R.1.eval y = hg.eval (Q.1.eval x) :=
      funext fun x => funext fun y => propext (e x y)
    refine ⟨?_,fun d => ⟨hg.eval d,?_⟩⟩
    · rw [eq]
      exact (graph_iff Z Q R hg.eval).mpr ⟨g,hg.rep⟩
    · intro x y hx
      rw [e,hx]

/-- An internal surjection on representatives extends to an arbitrary
outer sort by fixing that coordinate. -/
theorem product_cover (S : V) (q : V) {X D : V} (hq : M.Cover q X D) :
    ∃ g, M.Cover g (Z.prod S X) (Z.prod S D) ∧
      ∀ s x d, M.E s S → (M.App g (M.op s x) (M.op s d) ↔ M.App q x d) := by
  let t (a b : V) := ∃ s x d, a = M.op s x ∧ b = M.op s d ∧ M.App q x d
  have iff_t (s x b) : t (M.op s x) b ↔ ∃ d, b = M.op s d ∧ M.App q x d := by
    constructor
    · rintro ⟨v,w,d,h,e,hd⟩
      obtain ⟨rfl,rfl⟩ := Z.op_inj.mp h
      exact ⟨_,e,hd⟩
    · rintro ⟨d,e,hd⟩
      exact ⟨_,_,_,rfl,e,hd⟩
  have total : ∀ a, M.E a (Z.prod S X) →
      ∃ b, M.E b (Z.prod S D) ∧ t a b ∧ ∀ c, M.E c (Z.prod S D) → t a c → c = b := by
    intro a ha
    obtain ⟨s,x,hs,hx,rfl⟩ := Z.prod_iff.mp ha
    obtain ⟨d,hd,he,u⟩ := hq.1.2 _ hx
    refine ⟨_,Z.op_mem.mpr ⟨hs,hd⟩,(iff_t _ _ _).mpr ⟨_,rfl,he⟩,?_⟩
    intro c _ hc
    obtain ⟨y,rfl,hy⟩ := (iff_t _ _ _).mp hc
    rw [u _ hy]
  obtain ⟨g,hg,eg⟩ := Z.function (Z.prod S X) (Z.prod S D) t (by unfold t; zf_form) total
  have e (s x d) (hs : M.E s S) : M.App g (M.op s x) (M.op s d) ↔ M.App q x d := by
    rw [eg,iff_t]
    constructor
    · rintro ⟨_,_,k,h,hk⟩
      exact (Z.op_inj.mp h).2.symm ▸ hk
    · intro h
      obtain ⟨hx,hd⟩ := Z.app_mem hq.1 h
      exact ⟨Z.op_mem.mpr ⟨hs,hx⟩,Z.op_mem.mpr ⟨hs,hd⟩,_,rfl,h⟩
  refine ⟨g,⟨hg,?_⟩,e⟩
  intro b hb
  obtain ⟨s,d,hs,hd,rfl⟩ := Z.prod_iff.mp hb
  obtain ⟨x,hx,he⟩ := hq.2 _ hd
  exact ⟨_,Z.op_mem.mpr ⟨hs,hx⟩,(e _ _ _ hs).mpr he⟩

include Z in
/-- The pure outer graph uses no coding of S by reals. -/
theorem identity_cover (S : V) : ∃ g, M.Cover g S S ∧ ∀ s, M.E s S → M.App g s s := by
  obtain ⟨g,hg,eg⟩ := Z.function S S (fun x y => y = x) (by zf_form)
    (fun x hx => ⟨x,hx,rfl,fun _ _ h => h⟩)
  have e (s) (hs : M.E s S) := (eg s s).mpr ⟨hs,hs,rfl⟩
  exact ⟨g,⟨hg,fun s hs => ⟨s,hs,e s hs⟩⟩,e⟩

/-- The row relation R(x,y) is an object of the structure. These
conditions refer only to x,y,z in X. -/
def EquivOn (M : Ops V) (X r : V) :=
  (∀ x, M.E x X → M.App r x x) ∧
  (∀ x y, M.E x X → M.E y X → M.App r x y → M.App r y x) ∧
  (∀ x y z, M.E x X → M.E y X → M.E z X → M.App r x y → M.App r y z → M.App r x z)

def ClassOf (M : Ops V) (X r x d : V) :=
  ∀ y, M.E y d ↔ M.E y X ∧ M.App r x y

include Z in
/-- Quotient by a coded equivalence relation, as the internal set of
equivalence classes. Its quotient map has exactly that kernel.
This construction needs no choice of representatives. -/
theorem quotient_cover (X r : V) (he : M.EquivOn X r) :
    ∃ D q, M.Cover q X D ∧
      (∀ x d, M.App q x d ↔ M.E x X ∧ M.ClassOf X r x d) ∧
      (∀ x y d e, M.App q x d → M.App q y e → (d = e ↔ M.App r x y)) := by
  obtain ⟨D,hD⟩ := Z.sep (M.pow X)
    (fun d => ∃ x, M.E x X ∧ M.ClassOf X r x d) (by unfold ClassOf; zf_form)
  have mem {x d} (hx : M.E x X) (hd : M.ClassOf X r x d) : M.E d D :=
    (hD _).mpr ⟨Z.pow.mpr (fun y hy => ((hd y).mp hy).1),x,hx,hd⟩
  have total : ∀ x, M.E x X → ∃ d, M.E d D ∧ M.ClassOf X r x d ∧
      ∀ e, M.E e D → M.ClassOf X r x e → e = d := by
    intro x hx
    obtain ⟨d,hd⟩ := Z.sep X (fun y => M.App r x y) (by zf_form)
    exact ⟨d,mem hx hd,hd,fun e _ h => Z.ext fun y => (h y).trans (hd y).symm⟩
  obtain ⟨q,hq,h⟩ := Z.function X D (M.ClassOf X r) (by unfold ClassOf; zf_form) total
  have eq (x d) : M.App q x d ↔ M.E x X ∧ M.ClassOf X r x d := by
    rw [h]
    exact ⟨fun ⟨hx,_,hd⟩ => ⟨hx,hd⟩,fun ⟨hx,hd⟩ => ⟨hx,mem hx hd,hd⟩⟩
  refine ⟨D,q,⟨hq,?_⟩,eq,?_⟩
  · intro d hd
    obtain ⟨_,x,hx,he'⟩ := (hD d).mp hd
    exact ⟨x,hx,(eq _ _).mpr ⟨hx,he'⟩⟩
  · intro x y d e h1 h2
    obtain ⟨hx,hd⟩ := (eq _ _).mp h1
    obtain ⟨hy,hE⟩ := (eq _ _).mp h2
    constructor
    · rintro rfl
      exact ((hd y).mp ((hE y).mpr ⟨hy,he.1 _ hy⟩)).2
    · intro hxy
      apply Z.ext
      intro z
      rw [hd,hE]
      exact ⟨fun ⟨hz,hxz⟩ => ⟨hz,he.2.2 _ _ _ hy hx hz (he.2.1 _ _ hx hy hxy) hxz⟩,
        fun ⟨hz,hyz⟩ => ⟨hz,he.2.2 _ _ _ hx hy hz hxy hyz⟩⟩

/-- The endpoint stores its relation as a family at s whose test point
is a pair of raw arrays (x,y). The reindexing between (s,(x,y))
and ((s,x),y) must itself take place in the structure. -/
def JointGraph (S : V) (f : M.El (Z.prod S D) → M.El F) :=
  ∃ B, ∀ (s : M.El S) (x : M.El X) (y : M.El Y),
    M.App B s.val (M.op x.val y.val) ↔
      R.1.eval y = f ⟨M.op s.val (Q.1.eval x).val, Z.op_mem.mpr ⟨s.property,(Q.1.eval x).property⟩⟩

theorem joint_graph_iff (S : V) (f : M.El (Z.prod S D) → M.El F) :
    JointGraph Z Q R S f ↔ M.MapInternal (Z.prod S D) F f := by
  obtain ⟨g,hg,e⟩ := product_cover Z S q Q
  rw [← graph_iff Z hg R]
  let pt (s : M.El S) (x : M.El X) : M.El (Z.prod S X) :=
    ⟨M.op s.val x.val,Z.op_mem.mpr ⟨s.property,x.property⟩⟩
  have eval (s : M.El S) (x : M.El X) :
      hg.1.eval (pt s x) =
        ⟨M.op s.val (Q.1.eval x).val, Z.op_mem.mpr ⟨s.property,(Q.1.eval x).property⟩⟩ :=
    ((hg.1.rep.iff_app _ _).mp ((e _ _ _ s.property).mpr (Q.1.rep.2 x))).symm
  constructor
  · rintro ⟨B,hb⟩
    obtain ⟨A,ha,ea⟩ := Z.graph (Z.prod S X) Y
      (fun a y => ∃ s x, a = M.op s x ∧ M.App B s (M.op x y)) (by zf_form)
    refine ⟨A,fun z hz => Z.prod_iff.mp (ha _ hz),?_⟩
    intro a y
    obtain ⟨s,x,hs,hx,h⟩ := Z.prod_iff.mp a.property
    let u : M.El S := ⟨s,hs⟩
    let v : M.El X := ⟨x,hx⟩
    have h' : a = pt u v := Subtype.ext h
    subst a
    change M.App A (M.op s x) y.val ↔ R.1.eval y = f (hg.1.eval (pt u v))
    rw [ea,eval,← hb]
    constructor
    · rintro ⟨_,_,p,t,hk,hb'⟩
      obtain ⟨rfl,rfl⟩ := Z.op_inj.mp hk
      exact hb'
    · intro h'
      exact ⟨(pt u v).property,y.property,s,x,rfl,h'⟩
  · rintro ⟨A,_,ea⟩
    obtain ⟨B,_,eb⟩ := Z.graph S (Z.prod X Y)
      (fun s b => ∃ x y, b = M.op x y ∧ M.App A (M.op s x) y) (by zf_form)
    refine ⟨B,?_⟩
    intro s x y
    have h : M.App A (M.op s.val x.val) y.val ↔
        R.1.eval y = f (hg.1.eval (pt s x)) := ea (pt s x) y
    rw [eb,← eval,← h]
    constructor
    · rintro ⟨_,_,v,w,hk,ha'⟩
      obtain ⟨rfl,rfl⟩ := Z.op_inj.mp hk
      exact ha'
    · intro h'
      exact ⟨s.property,Z.op_mem.mpr ⟨x.property,y.property⟩,_,_,rfl,h'⟩

/-- This is the graph restriction on maps that use only the outer
point, as in the entire exceptional output block. -/
def OuterGraph (S : V) (f : M.El S → M.El F) :=
  ∃ B, ∀ (s : M.El S) (y : M.El Y), M.App B s.val y.val ↔ R.1.eval y = f s

include Z in
theorem outer_graph_iff (S : V) (f : M.El S → M.El F) :
    OuterGraph R S f ↔ M.MapInternal S F f := by
  obtain ⟨g,hg,e⟩ := identity_cover Z S
  rw [← graph_iff Z hg R]
  have eq (s : M.El S) : hg.1.eval s = s := ((hg.1.rep.iff_app s s).mp (e _ s.property)).symm
  constructor
  · rintro ⟨B,hb⟩
    obtain ⟨A,ha,ea⟩ := Z.graph S Y (M.App B) (by zf_form)
    refine ⟨A,fun z hz => Z.prod_iff.mp (ha _ hz),?_⟩
    intro s y
    exact (ea _ _).trans ((and_iff_right s.property).trans
      ((and_iff_right y.property).trans ((hb s y).trans (Iff.of_eq (congrArg (fun a => R.1.eval y = f a) (eq s).symm)))))
  · rintro ⟨A,_,ha⟩
    refine ⟨A,fun s y => (ha s y).trans ?_⟩
    exact Iff.of_eq (congrArg (fun a => R.1.eval y = f a) (eq s))

end IU872.ZF.Ops
