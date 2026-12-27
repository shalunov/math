import RestrictedGroup1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

variable {Q Z : M.obj} {H : GroupCode M} {d : M.obj}

def Spike (M : ZFCModel.{0}) (z x f : M.obj) :=
  ∀ j a, M.atPair f j a → (j = z → a = x) ∧ (j ≠ z → Default M j a)

theorem spike_point (L : Family M k Q Z) (R : Restricted G k Z)
    (z : M.mem (diagram H d) Z) {x : M.obj} (hx : M.mem x H.carrier) :
    ∃ f, M.mem f G.carrier ∧ Spike M (diagram H d) x f := by
  obtain ⟨A,a⟩ := M.relate Z k (push (diagram H d) (M.env x))
    (fun s => (s 0 = s 2 → s 1 = s 3) ∧ (s 0 ≠ s 2 → Default M (s 0) (s 1)))
    (by unfold Default Components; sets16410)
  change M.Rel Z k A (fun j u => (j = diagram H d → u = x) ∧
    (j ≠ diagram H d → Default M j u)) at a
  obtain ⟨f,m,h⟩ := choose_rows L a (fun J b _ _ _ => by
    by_cases e : diagram J b = diagram H d
    · obtain ⟨rfl,rfl⟩ := same_diagram J e
      exact ⟨x,hx,fun _ => rfl,fun n => (n rfl).elim⟩
    · exact ⟨_,J.unit_mem,fun j => (e j).elim,fun _ => (default_iff J).mpr rfl⟩)
  have one := finite_adjoin (empty_finite M) (M.laws.empty_spec (diagram H d))
  refine ⟨f,(R.sections _).mpr ⟨m,?_,_,one,?_⟩,?_⟩
  · intro J b y
    by_cases e : diagram J b = diagram H d
    · obtain ⟨rfl,rfl⟩ := same_diagram J e
      exact (h _ z).1 rfl ▸ hx
    · rw [(default_iff J).mp ((h _ y).2 e)]
      exact J.unit_mem
  · intro J b y no
    exact (default_iff J).mp ((h _ y).2 (fun e => no ((M.adjoin_iff _ _ _).mpr (.inr e))))
  · intro j u p
    rw [← map_at m p]
    exact h _ (pair_domain m p).1

structure Axis (H : GroupCode M) (Z d f : M.obj) : Prop where
  embedding : Embedding H G f
  here : ∀ x, M.mem x H.carrier → M.app (M.app f x) (diagram H d) = x
  away : ∀ x, M.mem x H.carrier → ∀ (J : GroupCode M) b, M.mem (diagram J b) Z →
    diagram J b ≠ diagram H d → M.app (M.app f x) (diagram J b) = J.id

theorem coordinate_axis (L : Family M k Q Z) (R : Restricted G k Z)
    (z : M.mem (diagram H d) Z) : ∃ f, Axis G H Z d f := by
  obtain ⟨A,a⟩ := M.relate H.carrier G.carrier (M.env (diagram H d))
    (fun s => Spike M (s 2) (s 0) (s 1)) (by unfold Spike Default Components; sets16410)
  change M.Rel H.carrier G.carrier A (Spike M (diagram H d)) at a
  obtain ⟨f,m,h⟩ := ZFCModel.select a (fun _ hx => spike_point G L R z hx)
  have ev (x) (hx : M.mem x H.carrier) := ((R.sections _).mp (m.2 _ hx).1).1
  have here (x) (hx : M.mem x H.carrier) : M.app (M.app f x) (diagram H d) = x :=
    (h x hx _ _ ((ev _ hx).2 _ z).2).1 rfl
  have away (x) (hx : M.mem x H.carrier) (J : GroupCode M) b (y : M.mem (diagram J b) Z)
      (e : diagram J b ≠ diagram H d) : M.app (M.app f x) (diagram J b) = J.id :=
    (default_iff J).mp ((h x hx _ _ ((ev _ hx).2 _ y).2).2 e)
  refine ⟨f,⟨⟨m,?_,?_⟩,?_⟩,here,away⟩
  · apply section_ext L R.sections (m.2 _ H.unit_mem).1 G.unit_mem
    intro J b y
    rw [R.neutral _ _ y]
    by_cases e : diagram J b = diagram H d
    · rw [e,here _ H.unit_mem]
      exact (congrArg GroupCode.id (same_diagram J e).1).symm
    · exact away _ H.unit_mem _ _ y e
  · intro x y hx hy
    have hp := product_mem H hx hy
    have u := (m.2 _ hx).1
    have v := (m.2 _ hy).1
    apply section_ext L R.sections (m.2 _ hp).1 (product_mem G u v)
    intro J b j
    rw [R.product _ _ u v _ _ j]
    by_cases e : diagram J b = diagram H d
    · rw [e,here _ hp,here _ hx,here _ hy]
      exact congrArg (fun A : GroupCode M => A.prod x y) (same_diagram J e).1.symm
    · rw [away _ hp _ _ j e,away _ hx _ _ j e,away _ hy _ _ j e]
      exact (J.unit_law _ J.unit_mem).1.symm
  · intro x y hx hy e
    exact (here _ hx).symm.trans ((congrArg (fun w => M.app w (diagram H d)) e).trans (here _ hy))

def EveryTest (M : ZFCModel.{0}) (x y u : M.obj) :=
  ∀ z a b A m e i r, M.atPair x z a → M.atPair y z b → Components M z A m e i r →
    Test M r a b u

def SupGraph (Z r : M.obj) :=
  ∀ x y, M.mem x G.carrier → M.mem y G.carrier → ∀ q : Radius M,
    q.small r x y ↔ ∀ (J : GroupCode M) b, M.mem (diagram J b) Z →
      q.small b (M.app x (diagram J b)) (M.app y (diagram J b))

theorem sup_graph (L : Family M k Q Z) (R : Restricted G k Z) (h : Fractions M Q) :
    ∃ r, SupGraph G Z r := by
  obtain ⟨P,p⟩ := M.cartesian G.carrier G.carrier
  obtain ⟨r,c⟩ := M.relate P Q (M.env P)
    (fun v => ∃ x y, v 0 = M.ordered x y ∧ EveryTest M x y (v 1))
    (by unfold EveryTest Components Test; sets16410)
  change M.Rel P Q r (fun z u => ∃ x y, z = M.ordered x y ∧ EveryTest M x y u) at c
  refine ⟨r,fun x y hx hy q => (c.2 _ _ (prod_hit p hx hy) (h.has q)).trans ⟨?_,?_⟩⟩
  have mx := ((R.sections _).mp hx).1
  have my := ((R.sections _).mp hy).1
  · rintro ⟨_,_,eq,all⟩ J b j
    obtain ⟨rfl,rfl⟩ := ordered_inj eq
    exact test_iff.mp (all _ _ _ J.carrier J.mul J.id J.inv b (mx.2 _ j).2 (my.2 _ j).2
      (components_iff.mpr rfl))
  · intro all
    refine ⟨x,y,rfl,?_⟩
    intro z a b A m e i d xa yb C
    have mx := ((R.sections _).mp hx).1
    have my := ((R.sections _).mp hy).1
    have hz := (pair_domain mx xa).1
    obtain ⟨J,u,_,rfl,_⟩ := L _ hz
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tuple_inj (components_iff.mp C)
    rw [← map_at mx xa,← map_at my yb]
    exact test_iff.mpr (all _ _ hz)

end IU1796.Ground
