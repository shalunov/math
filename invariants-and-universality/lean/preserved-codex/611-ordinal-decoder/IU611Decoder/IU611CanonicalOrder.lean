import IU611DefinitionTable

/-! Use the released native least-definition order. Parameters enter via
the canonical internal table, never as nonlogical constants of a native
decoder. The domain of the well-order remains the original rooted T(a). -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable [z : ZF M] {a b c d e f g h i j k l m n p q r s t v w x y : M.obj}

variable {u : M.obj}

def OrderedBy (M : Sets.{u}) [ZF M] (u v a w : M.obj) :=
  ∃ t r, TC M a t ∧ IndexTable M u v t r ∧ Native.OrderSpec (reader M) r t w

def CoveredBy (M : Sets.{u}) [ZF M] (u v a : M.obj) :=
  ∀ t, TC M a t → ∀ x, M.mem x t → RelativeOD M u v x

omit z in
theorem D.tc {a t : α → M.obj} (ha : E.V a) (ht : E.V t) :
    D E (fun x => TC M (a x) (t x)) := by unfold TC;fo

theorem D.orderSpec {r t w : α → M.obj} (d : Native.Decoder M)
    (hr : E.V r) (ht : E.V t) (hw : E.V w) :
    D E (fun x => Native.OrderSpec d (r x) (t x) (w x)) := by
  let e : IU622.Env M α := ⟨fun x => push (r x) (push (t x) (env (w x)))⟩
  obtain ⟨p,h⟩ := Native.order_def (E:=e) (Native.pureZF z) d
    (a:=r) (T:=t) (w:=w) ⟨0,fun _ => rfl⟩ ⟨1,fun _ => rfl⟩ ⟨2,fun _ => rfl⟩
  refine ⟨_,e.get,?_,h⟩
  rintro (_|_|i)
  · exact hr
  · exact ht
  exact hw

theorem D.orderedBy {u v a w : α → M.obj} (hu : E.V u) (hv : E.V v)
    (ha : E.V a) (hw : E.V w) :
    D E (fun x => OrderedBy M (u x) (v x) (a x) (w x)) := by
  unfold OrderedBy
  repeat' first | apply D.tc | apply D.indexTable | apply D.orderSpec | foStep

theorem D.coveredBy {u v a : α → M.obj} (hu : E.V u) (hv : E.V v) (ha : E.V a) :
    D E (fun x => CoveredBy M (u x) (v x) (a x)) := by
  unfold CoveredBy
  repeat' first | apply D.tc | apply D.relativeOD | foStep

theorem orderedByExists (u v a : M.obj) : ∃ w, OrderedBy M u v a w := by
  obtain ⟨t,ht⟩ := tcExists a
  obtain ⟨r,hr⟩ := indexTableExists u v t
  obtain ⟨_,h⟩ := Native.order_spec_exists (Native.pureZF z) (reader M) r t
  exact ⟨_,_,_,ht,hr,h⟩

theorem OrderedBy.unique (h : OrderedBy M u v a w) (k : OrderedBy M u v a e) : w = e := by
  obtain ⟨_,_,ht,hr,l⟩ := h
  obtain ⟨_,_,ht',hr',l'⟩ := k
  obtain rfl := tcUnique ht ht'
  obtain rfl := hr.unique hr'
  exact Native.order_spec_unique (Native.pureZF z) l l'

theorem OrderedBy.wellOrder (h : OrderedBy M u v a w) (k : CoveredBy M u v a) :
    ∃ t, TC M a t ∧ WellOrder M w t := by
  obtain ⟨_,_,ht,hr,l⟩ := h
  exact ⟨_,ht,Native.order_to_original z (Native.order_spec_well_orders
    (Native.pureZF z) (reader M) l (fun _ hx => (hr.exact hx).mp (k _ ht _ hx)))⟩

def CoveredPart (M : Sets.{u}) [ZF M] (s b u d : M.obj) :=
  ∀ a, M.mem a d ↔ M.mem a s ∧ ∃ v, M.atPair b a v ∧ CoveredBy M u v a

theorem coveredPartExists (s b u : M.obj) : ∃ d, CoveredPart M s b u d :=
  separate s (P:=fun a => ∃ v, M.atPair b a v ∧ CoveredBy M u v a)
    (by repeat' first | apply D.coveredBy | foStep)

theorem coveredAssignment (hb : GraphOn M b s) (h : CoveredPart M s b u d) :
    Simultaneous M d := by
  let R := fun a w => ∃ v, M.atPair b a v ∧ OrderedBy M u v a w
  have tot (a) (ha : M.mem a d) : ∃ w, R a w ∧ ∀ t, R a t → t = w := by
    obtain ⟨l,_⟩ := (h _).mp ha
    obtain ⟨w,k⟩ := orderedByExists u (M.app b a) a
    refine ⟨w,⟨_,hb.2 _ l,k⟩,?_⟩
    rintro t ⟨_,e,g⟩
    rw [(val hb e).2] at g
    exact g.unique k
  obtain ⟨f,hf,p⟩ := buildGraph d (R:=R)
    (by unfold R;repeat' first | apply D.orderedBy | foStep) tot
  refine ⟨_,hf,fun a ha => ?_⟩
  obtain ⟨_,_,e,g⟩ := (h _).mp ha
  obtain ⟨_,l,k⟩ := p _ ha
  rw [(val hb e).2] at g
  rw [(val hb l).2] at k
  exact k.wellOrder g

theorem missingDefinition (hb : GraphOn M b s) (u : M.obj) (h : ¬ Simultaneous M s) :
    ∃ a t x, M.mem a s ∧ TC M a t ∧ M.mem x t ∧ ¬ RelativeOD M u (M.app b a) x := by
  apply Classical.byContradiction
  intro bad
  apply h
  apply coveredAssignment (u:=u) hb
  intro a
  refine ⟨fun ha => ⟨ha,_,hb.2 _ ha,?_⟩,And.left⟩
  exact fun t ht x hx => Classical.byContradiction fun n => bad ⟨_,_,_,ha,ht,hx,n⟩

end IU611.L
