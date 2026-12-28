import RelaySeedQuotientNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {X Y j P A B : V.obj}

private def ProductPairIn (V : ZFCModel.{0}) (X A B P : V.obj) :=
  ∀ a, V.mem a X → V.mem a A → ∀ b, V.mem b X → V.mem b B →
    ∃ p, V.mem p X ∧ V.mem p P ∧ OrderedIn V X p a b

private theorem productPairIn_adm (V : ZFCModel.{0}) :
    Adm V (fun X s => ProductPairIn V X (s 0) (s 1) (s 2)) := by
  have ord := ordered_test V 5 3 4 (by decide) (by decide) (by decide)
  have q := ((Emb.member V 4 1).imp (((Emb.member V 5 2).and ord).some 5)).all 4
  refine ((Emb.member V 3 0).imp q |>.all 3).congr ?_
  intro Z v
  simp (disch := decide) only [ProductPairIn,Function.update_self,Function.update_of_ne]

/-- Arbitrary image seeds have a common actual binary-product support,
not just when they are images of old ground seeds. -/
theorem elementary_product_seed (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (aX : V.mem A X) (bX : V.mem B X) (pX : V.mem P X) (p : V.Product A B P)
    {u v : V.obj} (uy : V.mem u (V.app j A)) (vy : V.mem v (V.app j B)) :
    V.mem (V.ordered u v) (V.app j P) := by
  have ground : ProductPairIn V X A B P := by
    intro a ax aa b bx bb
    have w := (p _).mpr ⟨a,b,aa,bb,rfl⟩
    have wX := tx _ pX _ w
    exact ⟨_,wX,w,(ordered_in_iff tx wX ax bx).mpr rfl⟩
  have image := (e.transfer3 (productPairIn_adm V) aX bX pX).mp ground
  have uY := ty _ (e.1.2 _ aX).1 _ uy
  have vY := ty _ (e.1.2 _ bX).1 _ vy
  obtain ⟨w,wY,wp,ord⟩ := image _ uY uy _ vY vy
  exact (ordered_in_iff ty wY uY vY).mp ord ▸ wp

private def ProjIn (V : ZFCModel.{0}) (X P f : V.obj) (left : Bool) :=
  ∀ p, V.mem p X → V.mem p P → ∀ a, V.mem a X → ∀ b, V.mem b X →
    OrderedIn V X p a b → graphIn V X f p (if left then a else b)

private theorem projIn_adm (V : ZFCModel.{0}) (left : Bool) :
    Adm V (fun X s => ProjIn V X (s 0) (s 1) left) := by
  have ord := ordered_test V 2 3 4 (by decide) (by decide) (by decide)
  cases left
  · have g := graphIn_adm V 1 2 4 (by decide) (by decide) (by decide)
    refine ((Emb.member V 2 0).imp (((ord.imp g).all 4).all 3) |>.all 2).congr ?_
    intro Z v
    simp (disch := decide) only [ProjIn,Bool.false_eq_true,ite_false,Function.update_self,Function.update_of_ne]
  · have g := graphIn_adm V 1 2 3 (by decide) (by decide) (by decide)
    refine ((Emb.member V 2 0).imp (((ord.imp g).all 4).all 3) |>.all 2).congr ?_
    intro Z v
    simp (disch := decide) only [ProjIn,ite_true,Function.update_self,Function.update_of_ne]

def productProjectionRule (V : ZFCModel.{0}) (P f : V.obj) (left : Bool) :=
  ∀ a b, V.mem (V.ordered a b) P → V.atPair f (V.ordered a b) (if left then a else b)

theorem elementary_productProjectionRule (e : Elementary V X Y j)
    (tx : V.isTrans X) (ty : V.isTrans Y) {f : V.obj}
    (pX : V.mem P X) (fX : V.mem f X) (left : Bool)
    (h : productProjectionRule V P f left) :
    productProjectionRule V (V.app j P) (V.app j f) left := by
  have p : ProjIn V X P f left := by
    intro t tX tp a aX b bX ord
    have eq := (ordered_in_iff tx tX aX bX).mp ord
    subst t
    have side : V.mem (if left then a else b) X := by cases left <;> assumption
    exact (graphIn_iff tx fX tX side).mpr (h _ _ tp)
  have q := (e.transfer3 (projIn_adm V left) pX fX fX).mp p
  intro a b t
  have tY := ty _ (e.1.2 _ pX).1 _ t
  have sY := ty _ tY _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  have aY := ty _ sY _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have bY := ty _ sY _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  have side : V.mem (if left then a else b) Y := by cases left <;> assumption
  exact (graphIn_iff ty (e.1.2 _ fX).1 tY side).mp
    (q _ tY t _ aY _ bY ((ordered_in_iff ty tY aY bY).mpr rfl))

/-- Maps from a product to either coordinate are actual ground functions,
and their whole graphs lie in any transitive local domain containing the
corresponding products of domain and codomain. -/
theorem productProjection_exists (V : ZFCModel.{0}) {A B P Q : V.obj}
    (p : V.Product A B P) (left : Bool)
    (q : V.Product P (if left then A else B) Q) :
    ∃ f, V.Map f P (if left then A else B) ∧ V.mem f (V.power Q) ∧ productProjectionRule V P f left := by
  let W := if left then A else B
  have all {a b : V.obj} (ac : V.mem a A) (bc : V.mem b B) :
      V.mem (if left then a else b) W := by cases left <;> assumption
  obtain ⟨f,r⟩ := V.relate P W (push A (V.env B))
    (fun s => ∃ a b, V.mem a (s 2) ∧ V.mem b (s 3) ∧ s 0 = V.ordered a b ∧
      s 1 = if left then a else b) (by
      cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> sets16410)
  change V.Rel P W f (fun z y => ∃ a b, V.mem a A ∧ V.mem b B ∧ z = V.ordered a b ∧
    y = if left then a else b) at r
  have m := (r.map (by
    intro z zp
    obtain ⟨a,b,ha,hb,rfl⟩ := (p _).mp zp
    refine ⟨_,all ha hb,⟨a,b,ha,hb,rfl,rfl⟩,?_⟩
    rintro y _ ⟨u,v,_,_,e,eq⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact eq)).1
  refine ⟨f,m,(V.laws.power_spec _ _).mpr ?_,?_⟩
  · intro x hx
    exact (q _).mpr (r.1 _ hx)
  · intro a b z
    obtain ⟨u,v,ha,hb,e⟩ := (p _).mp z
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact (r.2 _ _ z (all ha hb)).mpr ⟨a,b,ha,hb,rfl,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
