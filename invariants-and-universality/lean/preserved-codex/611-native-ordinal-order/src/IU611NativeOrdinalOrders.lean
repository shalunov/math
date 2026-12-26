import IU622Union
import IU622Prefix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

open IU16410 IU622

universe u
namespace IU611.Native
variable {M : Sets.{u}}

/-- A first-order ordinal decoder. This is the interface for the definability
lemma, not an assumption of well-orderability or a choice function. -/
structure Decoder (M : Sets.{u}) where
  reads : M.obj → M.obj → M.obj → Prop
  definable : ∀ {A : Type u} {E : Env M A} {a i x : A → M.obj},
    V E a → V E i → V E x → D E (fun t => reads (a t) (i t) (x t))
  functional : ∀ a i x y, reads a i x → reads a i y → x = y

def Key (d : Decoder M) (a x i : M.obj) : Prop :=
  M.Ordinal i ∧ d.reads a i x ∧ ∀ j, M.mem j i → ¬ d.reads a j x

def RankedBefore (d : Decoder M) (a T x y : M.obj) : Prop :=
  M.mem x T ∧ M.mem y T ∧ ∃ i j, Key d a x i ∧ Key d a y j ∧ M.mem i j

variable {A : Type u} {E : Env M A} {a x y i T : A → M.obj}

theorem key_def (d : Decoder M) (ha : V E a) (hx : V E x) (hi : V E i) :
    D E (fun z => Key d (a z) (x z) (i z)) := by
  unfold Key
  apply D.and hi.ordinal
  apply D.and (d.definable ha hi hx)
  apply D.all
  exact ((last E).mem hi.up).imp (d.definable ha.up (last E) hx.up).neg

theorem before_def (d : Decoder M) (ha : V E a) (ht : V E T) (hx : V E x) (hy : V E y) :
    D E (fun z => RankedBefore d (a z) (T z) (x z) (y z)) := by
  unfold RankedBefore
  apply D.and (hx.mem ht)
  apply D.and (hy.mem ht)
  apply D.ex
  apply D.ex
  exact (key_def d ha.up.up hx.up.up (last E).up).and
    ((key_def d ha.up.up hy.up.up (last E.up)).and ((last E).up.mem (last E.up)))

private theorem below_ordinal {j i : M.obj} (hi : M.Ordinal i) (h : M.mem j i) :
    M.Ordinal j :=
  ⟨hi.2.1 _ h, fun _ hx => hi.2.1 _ (hi.1 _ h _ hx),
    fun _ _ hx hy => hi.2.2 _ _ (hi.1 _ h _ hx) (hi.1 _ h _ hy)⟩

private theorem least_among_ordinals (Z : IU622.ZF M) (s : Nat → M.obj) (p : M.obj → Prop)
    (dp : D (M:=M) ⟨fun i => push i s⟩ p)
    (h : ∃ i, M.Ordinal i ∧ p i) :
    ∃ i, M.Ordinal i ∧ p i ∧ ∀ j, M.mem j i → ¬ p j := by
  obtain ⟨b,hb,hb'⟩ := h
  obtain ⟨i,hi,pi,no⟩ := least Z s (M.succ b) p dp
    ⟨b,(mem_succ Z _ _).mpr (.inr rfl),hb'⟩
  rcases (mem_succ Z _ _).mp hi with hi' | hi'
  · exact ⟨i,below_ordinal hb hi',pi,fun j hj pj => no j
      ((mem_succ Z _ _).mpr (.inl (hb.1 _ hi' _ hj))) pj hj⟩
  · subst i
    exact ⟨b,hb,pi,fun j hj pj => no j ((mem_succ Z _ _).mpr (.inl hj)) pj hj⟩

theorem key_exists (Z : IU622.ZF M) (d : Decoder M) (a x : M.obj)
    (h : ∃ i, M.Ordinal i ∧ d.reads a i x) : ∃ i, Key d a x i := by
  let s := push a (fun _ => x)
  apply least_among_ordinals Z s (fun i => d.reads a i x) ?_ h
  exact d.definable ⟨1,fun _ => rfl⟩ ⟨0,fun _ => rfl⟩ ⟨2,fun _ => rfl⟩

theorem key_unique (Z : IU622.ZF M) {d : Decoder M} {a x i j : M.obj}
    (h : Key d a x i) (k : Key d a x j) : i = j := by
  rcases ordinal_compare Z h.1 k.1 with eq|ij|ji
  · exact eq
  · exact (k.2.2 _ ij h.2.1).elim
  · exact (h.2.2 _ ji k.2.1).elim

private theorem minimum_of_subset (Z : IU622.ZF M) (d : Decoder M) (a B : M.obj)
    (ne : ∃ x, M.mem x B) (has : ∀ x, M.mem x B → ∃ i, M.Ordinal i ∧ d.reads a i x) :
    ∃ x i, M.mem x B ∧ Key d a x i ∧
      ∀ j y, M.mem j i → M.mem y B → ¬ d.reads a j y := by
  let s := push a (fun _ => B)
  let E' : Env M M.obj := ⟨fun i => push i s⟩
  have dp : D E' (fun i => ∃ x, M.mem x B ∧ d.reads a i x) := by
    apply D.ex
    exact ((last E').mem ⟨3,fun _ => rfl⟩).and
      (d.definable ⟨2,fun _ => rfl⟩ ⟨1,fun _ => rfl⟩ (last E'))
  obtain ⟨x,hx⟩ := ne
  obtain ⟨i,hi,h⟩ := has x hx
  obtain ⟨j,hj,⟨x',hx',r⟩,no⟩ :=
    least_among_ordinals Z s (fun i => ∃ x, M.mem x B ∧ d.reads a i x)
      dp ⟨i,hi,x,hx,h⟩
  refine ⟨x',j,hx',⟨hj,r,fun k kj rk => no k kj ⟨x',hx',rk⟩⟩,?_⟩
  exact fun k y kj hy rk => no k kj ⟨y,hy,rk⟩

def OrderSpec (d : Decoder M) (a T W : M.obj) : Prop :=
  ∀ z, M.mem z W ↔ ∃ x y, z = M.ordered x y ∧ RankedBefore d a T x y

theorem order_def (Z : IU622.ZF M) (d : Decoder M) {w : A → M.obj}
    (ha : V E a) (hT : V E T) (hw : V E w) :
    D E (fun v => OrderSpec d (a v) (T v) (w v)) := by
  unfold OrderSpec
  apply D.all
  apply D.iff ((last E).mem hw.up)
  apply D.ex
  apply D.ex
  exact (V.ordered Z (last E.up).up (last E.up.up) (last E).up.up).and
    (before_def d ha.up.up.up hT.up.up.up (last E.up).up (last E.up.up))

theorem order_spec_unique (Z : IU622.ZF M) {d : Decoder M} {a T W U : M.obj}
    (h : OrderSpec d a T W) (k : OrderSpec d a T U) : W = U :=
  Z.ext W U (fun z => (h z).trans (k z).symm)

theorem order_spec_well_orders (Z : IU622.ZF M) (d : Decoder M) {a T W : M.obj}
    (h : OrderSpec d a T W)
    (has : ∀ x, M.mem x T → ∃ i, M.Ordinal i ∧ d.reads a i x) : IU622.WellOrders M W T := by
  have bit (x y : M.obj) : M.atPair W x y ↔ RankedBefore d a T x y := by
    constructor
    · intro p
      obtain ⟨v,w,e,k⟩ := (h _).mp p
      obtain ⟨rfl,rfl⟩ := ord_inj Z e
      exact k
    · exact fun p => (h _).mpr ⟨x,y,rfl,p⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,y,e,hx,hy,_⟩ := (h z).mp hz
    exact ⟨x,y,hx,hy,e⟩
  · intro x _ xx
    obtain ⟨_,_,i,j,ki,kj,ij⟩ := (bit _ _).mp xx
    exact not_mem_self Z j (key_unique Z ki kj ▸ ij)
  · intro x y hx hy
    obtain ⟨i,ki⟩ := key_exists Z d a x (has _ hx)
    obtain ⟨j,kj⟩ := key_exists Z d a y (has _ hy)
    rcases ordinal_compare Z ki.1 kj.1 with e|ij|ji
    · subst j
      exact .inl (d.functional _ _ _ _ ki.2.1 kj.2.1)
    · exact .inr (.inl ((bit _ _).mpr ⟨hx,hy,i,j,ki,kj,ij⟩))
    · exact .inr (.inr ((bit _ _).mpr ⟨hy,hx,j,i,kj,ki,ji⟩))
  · intro x y z xy yz
    obtain ⟨hx,_,i,j,ki,kj,ij⟩ := (bit _ _).mp xy
    obtain ⟨_,hz,k,l,kk,kl,kl'⟩ := (bit _ _).mp yz
    have eq := key_unique Z kj kk
    subst k
    exact (bit _ _).mpr ⟨hx,hz,i,l,ki,kl,kl.1.1 _ kl' _ ij⟩
  · intro U sub ne
    obtain ⟨x,i,hx,ki,no⟩ := minimum_of_subset Z d a U ne (fun x hx => has _ (sub _ hx))
    refine ⟨x,hx,?_⟩
    intro y hy yx
    obtain ⟨_,_,j,k,kj,kk,jk⟩ := (bit _ _).mp yx
    have eq := key_unique Z kk ki
    subst k
    exact no j y jk hy kj.2.1

theorem order_spec_exists (Z : IU622.ZF M) (d : Decoder M) (a T : M.obj) :
    ∃ W, OrderSpec d a T W := by
  let s := push a (fun _ => T)
  let E' : Env M (M.obj × M.obj × M.obj) :=
    ⟨fun v => push v.2.2 (push v.2.1 (push v.1 s))⟩
  have dd : D E' (fun v => RankedBefore d a T v.2.1 v.2.2) :=
    before_def d ⟨3,fun _ => rfl⟩ ⟨4,fun _ => rfl⟩ ⟨1,fun _ => rfl⟩ ⟨0,fun _ => rfl⟩
  obtain ⟨W,edges,hr⟩ :=
    table Z T T s (RankedBefore d a T) dd (fun _ _ h => ⟨h.1,h.2.1⟩)
  refine ⟨W,?_⟩
  intro z
  constructor
  · exact hr z
  · rintro ⟨x,y,rfl,h⟩
    exact (edges _ _).mpr h

/-- The family assignment is defined by its exact graph, not by making
independent choices of either codes or enumerations of the rooted T(a). -/
def Assigned (d : Decoder M) (a W : M.obj) : Prop :=
  ∃ T, IU622.TC M a T ∧ OrderSpec d a T W

theorem assigned_def (Z : IU622.ZF M) (d : Decoder M) {w : A → M.obj}
    (ha : V E a) (hw : V E w) :
    D E (fun v => Assigned d (a v) (w v)) := by
  unfold Assigned
  apply D.ex
  exact (V.tc ha.up (last E)).and (order_def Z d ha.up (last E) hw.up)

theorem assigned_unique (Z : IU622.ZF M) {d : Decoder M} {a W U : M.obj}
    (h : Assigned d a W) (k : Assigned d a U) : W = U := by
  obtain ⟨T,ht,ho⟩ := h
  obtain ⟨T',ht',hp⟩ := k
  obtain rfl := tc_unique Z ht ht'
  exact order_spec_unique Z ho hp

/-- Model-internal Replacement assembles one assignment for the family.
There is no external countable choice of well-orders. The remaining
mathematical premise is pointwise ordinal decodability, not a supplied
well-order, ordinal type, rank map, or already uniform family. -/
theorem simultaneous_well_orders_of_ordinal_decoder (Z : IU622.ZF M)
    (d : Decoder M) (S : M.obj)
    (tc : ∀ a, M.mem a S → ∃ T, IU622.TC M a T)
    (has : ∀ a T, M.mem a S → IU622.TC M a T →
      ∀ x, M.mem x T → ∃ i, M.Ordinal i ∧ d.reads a i x) :
    ∃ B f, M.Map f S B ∧ ∀ a, M.mem a S →
      ∃ T, IU622.TC M a T ∧ IU622.WellOrders M (M.app f a) T ∧ OrderSpec d a T (M.app f a) := by
  let s : Nat → M.obj := fun _ => S
  let E₁ : Env M (M.obj × M.obj) := ⟨fun v => push v.2 (push v.1 s)⟩
  have total (a : M.obj) (ha : M.mem a S) : ∃ W, Assigned d a W := by
    obtain ⟨T,ht⟩ := tc a ha
    obtain ⟨W,ho⟩ := order_spec_exists Z d a T
    exact ⟨W,T,ht,ho⟩
  obtain ⟨p,hp⟩ := (assigned_def (E:=E₁) Z d ⟨1,fun _ => rfl⟩ ⟨0,fun _ => rfl⟩)
  obtain ⟨B,hB⟩ := Z.replacement p s S (by
    intro a ha
    obtain ⟨W,hw⟩ := total a ha
    exact ⟨W,(hp (a,W)).mpr hw,fun U hu => assigned_unique Z ((hp (a,U)).mp hu) hw⟩)
  let E₂ : Env M (M.obj × M.obj × M.obj) :=
    ⟨fun v => push v.2.2 (push v.2.1 (push v.1 s))⟩
  have dd : D E₂ (fun v => M.mem v.2.1 S ∧ Assigned d v.2.1 v.2.2) := by
    have x : V E₂ (fun v => v.2.1) := ⟨1,fun _ => rfl⟩
    have y : V E₂ (fun v => v.2.2) := ⟨0,fun _ => rfl⟩
    exact (x.mem ⟨3,fun _ => rfl⟩).and (assigned_def Z d x y)
  obtain ⟨f,hf,fval⟩ := graph_of Z S B s (fun a W => M.mem a S ∧ Assigned d a W) dd (by
    rintro a W ⟨ha,hw⟩
    exact ⟨ha,(hB _).mpr ⟨a,ha,(hp (a,W)).mpr hw⟩⟩) (by
    intro a ha
    obtain ⟨W,hw⟩ := total a ha
    exact ⟨W,⟨ha,hw⟩,fun U hu => assigned_unique Z hu.2 hw⟩)
  refine ⟨B,f,hf,fun a ha => ?_⟩
  obtain ⟨T,ht,hs⟩ := (fval a ha).2
  exact ⟨T,ht,order_spec_well_orders Z d hs (has a T ha ht),hs⟩

#print axioms key_def
#print axioms before_def
#print axioms key_exists
#print axioms key_unique
#print axioms order_def
#print axioms order_spec_unique
#print axioms order_spec_well_orders
#print axioms order_spec_exists
#print axioms assigned_def
#print axioms assigned_unique
#print axioms simultaneous_well_orders_of_ordinal_decoder
#check simultaneous_well_orders_of_ordinal_decoder

end IU611.Native
