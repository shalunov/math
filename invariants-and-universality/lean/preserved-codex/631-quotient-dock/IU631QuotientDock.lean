import IU632Schroeder
import IU632Data
import IU633Quot

/-! Same-model crosswalk for Theorem 6.3.1: the support-class quotient
of the fixed-J theorem and the graph-class quotient of Rectangles. -/
open IU16410 IU823FO Classical
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-- Equality in the distinct quotient presentations has the identical
internal test on the same tape, at the model's own natural numbers. -/
theorem eq_support_iff_eq_graph (x y : Real M) :
    cls x = cls y ↔ IU633FO.cls x = IU633FO.cls y :=
  (cls_eq x y).trans (IU633FO.cls_eq x y).symm

private def SameTape (a b : M.obj) : Prop :=
  ∃ x : Real M, a = cls x ∧ b = IU633FO.cls x

private theorem sameTapeDef (M : Model.{u}) :
    D (base M).up (fun a => SameTape a.1 a.2) := by
  unfold SameTape
  apply D.exR
  apply D.and
  · exact (V.root M).up.up.eq (v_cls (RV.view (V.last _)))
  · exact (V.last (base M)).up.eq (IU633FO.clsDef (RV.view (V.last _)))

private theorem sameTape_value (x : Real M) :
    pick M.empty (SameTape (cls x)) = IU633FO.cls x := by
  apply pick_spec (p:=SameTape (cls x)) ⟨x,rfl,rfl⟩
  rintro _ ⟨y,e,rfl⟩
  exact ((eq_support_iff_eq_graph x y).mp e).symm

/-- The actual internal bijection, with its evaluation on every tape's
two classes fixed. The source is literally the fixed-J quotient. -/
theorem supportGraphBijection {G : M.obj} (hG : IU633FO.QuotSet M G) :
    ∃ f, graph M.mem f (fun a => M.mem a (quot M)) (fun b => M.mem b G) ∧
      (∀ b, M.mem b G → ∃! a, M.mem a (quot M) ∧ app M.mem f a b) ∧
      ∀ x : Real M, app M.mem f (cls x) (IU633FO.cls x) := by
  let F := fun a => pick M.empty (SameTape a)
  have spec (x : Real M) : F (cls x) = IU633FO.cls x := sameTape_value x
  have ok (a) (ha : M.mem a (quot M)) : M.mem (F a) G := by
    obtain ⟨x,rfl⟩ := (mem_quot M _).mp ha
    rw [spec]
    exact (hG _).mpr ⟨x,rfl⟩
  obtain ⟨f,hf,v⟩ := graph_exists_on (quot M) (B:=fun b => M.mem b G)
    (V.pick (r:=SameTape) (V.const M.empty) (sameTapeDef M)) ok
  have val (x : Real M) : app M.mem f (cls x) (IU633FO.cls x) := by
    have h := v (cls x) ((mem_quot M _).mpr ⟨x,rfl⟩)
    exact spec x ▸ h
  refine ⟨f,hf,?_,val⟩
  intro b hb
  obtain ⟨x,rfl⟩ := (hG b).mp hb
  refine ⟨cls x,⟨(mem_quot M _).mpr ⟨x,rfl⟩,val x⟩,?_⟩
  rintro a ⟨ha,e⟩
  obtain ⟨y,rfl⟩ := (mem_quot M a).mp ha
  apply (eq_support_iff_eq_graph y x).mpr
  exact (read_spec hf (val y)).symm.trans (read_spec hf e)

private def liftTagFn (f : M.obj) (p q : M.obj) : Prop :=
  ∃ a i b, p = M.ordered a i ∧ q = M.ordered b i ∧ app M.mem f a b

private theorem liftTagDef (f : M.obj) :
    D (base M).up (fun a => liftTagFn f a.1 a.2) := by
  unfold liftTagFn
  simp only [app_iff]
  fo

private theorem liftTagValue {A B f : M.obj}
    (hf : graph M.mem f (fun a => M.mem a A) (fun b => M.mem b B))
    {a b : M.obj} (ha : M.mem a A) (h : app M.mem f a b) (i : M.obj) :
    pick M.empty (liftTagFn f (M.ordered a i)) = M.ordered b i := by
  apply pick_spec (p:=liftTagFn f (M.ordered a i)) ⟨a,i,b,rfl,rfl,h⟩
  rintro _ ⟨a',i',x,e,rfl,k⟩
  obtain ⟨rfl,rfl⟩ := op_inj e
  have hb (v : M.obj) (hv : app M.mem f a v) : M.mem v B := by
    obtain ⟨p,hp,u⟩ := hv
    obtain ⟨y,z,_,hz,r⟩ := hf.1 _ hp
    have e := op_inj (((op_iff M _ _ _).mp r).symm.trans ((op_iff M _ _ _).mp u))
    exact e.2 ▸ hz
  obtain ⟨y,_,w⟩ := hf.2 _ ha
  rw [w _ ⟨hb _ k,k⟩,w _ ⟨hb _ h,h⟩]

/-- The same crosswalk lifts over every internal tag set, preserving
each tag literally. Both products are the actual native cart objects. -/
theorem supportGraphTagged {G K : M.obj} (hG : IU633FO.QuotSet M G) :
    ∃ f F, graph M.mem f (fun a => M.mem a (quot M)) (fun b => M.mem b G) ∧
      graph M.mem F (fun p => M.mem p (IU633FO.cart M (quot M) K))
        (fun p => M.mem p (IU633FO.cart M G K)) ∧
      (∀ q, M.mem q (IU633FO.cart M G K) →
        ∃! p, M.mem p (IU633FO.cart M (quot M) K) ∧ app M.mem F p q) ∧
      ∀ a b i, M.mem a (quot M) → M.mem i K → app M.mem f a b →
        app M.mem F (M.ordered a i) (M.ordered b i) := by
  obtain ⟨f,hf,onto,_⟩ := supportGraphBijection hG
  let QK := IU633FO.cart M (quot M) K
  let GK := IU633FO.cart M G K
  let F0 := fun p => pick M.empty (liftTagFn f p)
  have ok (p) (hp : M.mem p QK) : M.mem (F0 p) GK := by
    obtain ⟨a,i,rfl,ha,hi⟩ := (IU633FO.cart_spec _ _ _).mp hp
    obtain ⟨b,⟨hb,v⟩,_⟩ := hf.2 _ ha
    change M.mem (pick M.empty (liftTagFn f (M.ordered a i))) GK
    rw [liftTagValue hf ha v]
    exact (IU633FO.cart_spec _ _ _).mpr ⟨_,_,rfl,hb,hi⟩
  obtain ⟨F,hF,vF⟩ := graph_exists_on QK (B:=fun p => M.mem p GK)
    (V.pick (r:=liftTagFn f) (V.const M.empty) (liftTagDef f)) ok
  have val (a b i) (ha : M.mem a (quot M)) (hi : M.mem i K) (h : app M.mem f a b) :
      app M.mem F (M.ordered a i) (M.ordered b i) := by
    have w := vF (M.ordered a i) ((IU633FO.cart_spec _ _ _).mpr ⟨_,_,rfl,ha,hi⟩)
    rw [liftTagValue hf ha h] at w
    exact w
  refine ⟨f,F,hf,hF,?_,val⟩
  intro q hq
  obtain ⟨b,i,rfl,hb,hi⟩ := (IU633FO.cart_spec _ _ _).mp hq
  obtain ⟨a,⟨ha,h⟩,u⟩ := onto _ hb
  refine ⟨M.ordered a i,⟨(IU633FO.cart_spec _ _ _).mpr ⟨_,_,rfl,ha,hi⟩,
    val a b i ha hi h⟩,?_⟩
  rintro p ⟨hp,e⟩
  obtain ⟨x,j,rfl,hx,hj⟩ := (IU633FO.cart_spec _ _ _).mp hp
  obtain ⟨y,⟨_,w⟩,_⟩ := hf.2 _ hx
  have r := (read_spec hF (val x y j hx hj w)).symm.trans (read_spec hF e)
  obtain ⟨rfl,rfl⟩ := op_inj r
  rw [u _ ⟨hx,w⟩]

/-- The recipient is the original graph quotient used by Rectangles,
not an assumed set declared to be naturally equivalent. -/
theorem supportGraphForRectangles (M : Model.{u}) :
    ∃ G f, (IU633FO.model M).quotient M.omega M.empty (1 : N M).v G ∧
      graph M.mem f (fun a => M.mem a (quot M)) (fun b => M.mem b G) ∧
      (∀ b, M.mem b G → ∃! a, M.mem a (quot M) ∧ app M.mem f a b) ∧
      ∀ x : Real M, app M.mem f (cls x) (IU633FO.cls x) := by
  obtain ⟨G,h⟩ := IU633FO.quotient_exists M
  obtain ⟨f,hf,e,v⟩ := supportGraphBijection ((IU633FO.quotient_iff G).mp h)
  exact ⟨G,f,h,hf,e,v⟩

end InvariantsUniversality.Chapter6.InternalJ
