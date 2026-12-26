import AltCharts

/-! Model events and the generic measure operations needed below. -/
open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
open scoped Classical ENNReal
noncomputable section
namespace IU223.Alt

set_option maxHeartbeats 85000
set_option maxRecDepth 512
variable {M : U} {Z : TransitiveZF M} {α : Type*} {A : Box Z α}
variable {I J : Type} {L : ListIndex Z I} {K : ListIndex Z J}

open MeasureTheory

abbrev Event (Z : TransitiveZF M) := IU823.Sub M (Re Z).set
abbrev events (Z : TransitiveZF M) := (Re Z).sub

def codeSet (p : R M → Prop) := ZFSet.range (fun r : {x // p x} => real r.val.val)

theorem codeSet_spec {p : R M → Prop} (x : R M) : real x.val ∈ codeSet p ↔ p x := by
  rw [codeSet,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨y,hy⟩,h⟩
    exact (real_eq (x:=y) (y:=x)).mp h ▸ hy
  · intro h
    exact ⟨⟨x,h⟩,rfl⟩

theorem codeSet_sub (p : R M → Prop) : codeSet p ⊆ (Re Z).set := by
  intro t ht
  obtain ⟨y,rfl⟩ := ZFSet.mem_range.mp ht
  exact ((Re Z).spec _).mpr ⟨y.val,rfl⟩

theorem make_code {p : α → R M → Prop}
    (hp : D (A.prod (Re Z)) (fun e => p e.1 e.2)) :
    V A (fun a => codeSet (p a)) :=
  V.subset (Re Z) (fun _ => codeSet_sub _) (hp.congr (fun _ => (codeSet_spec _).symm))

theorem atPoint {p : α × R M → Prop} (h : D (A.prod (Re Z)) p) (a : α) :
    D (Re Z) (fun x => p (a,x)) :=
  h.comp (r:=fun x => (a,x)) ((V.const (A.mem a)).pairing (V.self (Re Z)))

theorem vpoint {p : α × R M → R M} (h : V (A.prod (Re Z)) (fun a => real (p a).val)) (a : α) :
    V (Re Z) (fun x => real (p (a,x)).val) :=
  h.comp (r:=fun x => (a,x)) ((V.const (A.mem a)).pairing (V.self (Re Z)))

theorem codeSet_mem {p : R M → Prop} (hp : D (Re Z) p) : codeSet p ∈ M := by
  have h := hp.comp (B:=(N Z).prod (Re Z)) (r:=Prod.snd) (V.snd _ _)
  exact (make_code (p:=fun _ => p) h).memM 0

def event {p : R M → Prop} (hp : D (Re Z) p) : Event Z :=
  ⟨codeSet p,codeSet_mem hp,codeSet_sub p⟩

theorem all_coded (Z : TransitiveZF M) : D (Re Z) (fun _ => True) :=
  ((V.self (Re Z)).eq (V.self _)).congr (by simp)

theorem event_coded (b : Event Z) : D (Re Z) (fun x => real x.val ∈ b.val) :=
  (V.self (Re Z)).mem (V.const b.property.1)

theorem mass_ext {p q : R M → Prop} (h : ∀ x, p x ↔ q x) : mass p = mass q :=
  congrArg mass (funext fun x => propext (h x))

theorem upper_exact (B : BorelAccuracy Z) {p : R M → Prop} (h : D (Re Z) p) :
    ∃ c : IU1082.Code, c.raw ∈ M ∧ (∀ x : R M, p x → x.val ∈ c.denote) ∧
      mass p = fairHaar c.denote := by
  obtain ⟨l,c,hl,hc,eq,lo,hi⟩ := B.sandwich p h
  refine ⟨c,hc,hi,le_antisymm (sInf_le ⟨c,hc,hi,rfl⟩) (le_sInf ?_)⟩
  rintro _ ⟨b,hb,k,rfl⟩
  rw [← eq]
  apply measure_mono_ae
  have u := B.reflection l b hl hb _ zero_mask
    (fun x y e t => k y (by rw [← show x = y from Subtype.ext e]; exact lo x t))
  exact u

theorem mass_null (B : BorelAccuracy Z) {p : R M → Prop} (h : D (Re Z) p) :
    mass p = 0 ↔ Full (fun x => ¬ p x) := by
  constructor
  · obtain ⟨c,hc,u,e⟩ := upper_exact B h
    exact fun t => ⟨c,hc,e.symm.trans t,fun x hx v => hx (u x v)⟩
  · rintro ⟨c,hc,n,e⟩
    apply le_antisymm _ bot_le
    exact sInf_le ⟨c,hc,fun x hx => Classical.byContradiction fun t => e x t hx,n.symm⟩

theorem mass_fin (B : BorelAccuracy Z) {p : R M → Prop} (h : D (Re Z) p) : mass p ≠ ⊤ := by
  obtain ⟨c,_,_,e⟩ := upper_exact B h
  exact e.symm ▸ measure_ne_top fairHaar c.denote

/-- Arbitrary labelled observations. A free uniform coordinate remains
available for thinning because the label only uses row zero. -/
structure Label (A : Box Z α) where
  get : α → R M → R M
  graph : V (A.prod (Re Z)) (fun a => real (get a.1 a.2).val)
  free : ∀ a x y, row Z 0 x = row Z 0 y → get a x = get a y

def Dom {Z : TransitiveZF M} (f g : R M → R M) (p q : R M → Prop) :=
  ∀ b : R M → Prop, D (Re Z) b →
    mass (fun x => p x ∧ b (f x)) ≤ mass (fun y => q y ∧ b (g y))

def Same {Z : TransitiveZF M} (f g : R M → R M) (p q : R M → Prop) :=
  ∀ b : R M → Prop, D (Re Z) b →
    mass (fun x => p x ∧ b (f x)) = mass (fun y => q y ∧ b (g y))

abbrev Pred (A : Box Z α) (p : α → R M → Prop) :=
  D (A.prod (Re Z)) (fun a => p a.1 a.2)

/-- The first two operations are a uniform Hahn test and conditional
thinning of a dominated image via a spare uniform variable. All inputs,
including the family of source restrictions, are internal. -/
structure Splitting (Z : TransitiveZF M) : Prop where
  hahn : ∀ {β : Type 1} {B : Box Z β} (f g : Label B) {p q}, Pred B p → Pred B q →
    ∃ h, Pred B h ∧ ∀ a,
      Dom (Z:=Z) (f.get a) (g.get a) (fun x => p a x ∧ h a (f.get a x))
        (fun x => q a x ∧ h a (g.get a x)) ∧
      Dom (Z:=Z) (g.get a) (f.get a) (fun x => q a x ∧ ¬ h a (g.get a x))
        (fun x => p a x ∧ ¬ h a (f.get a x))
  thin : ∀ {β : Type 1} {B : Box Z β} (f g : Label B) {p q}, Pred B p → Pred B q →
    (∀ a, Dom (Z:=Z) (f.get a) (g.get a) (p a) (q a)) →
    ∃ t, Pred B t ∧ ∀ a, (∀ x, t a x → q a x) ∧ Same (Z:=Z) (f.get a) (g.get a) (p a) (t a)
  add : ∀ {p q}, D (Re Z) p → D (Re Z) q → (∀ x, p x → ¬ q x) →
    mass (fun x => p x ∨ q x) = mass p + mass q
  series : ∀ {p : ℕ → R M → Prop}, Pred (N Z) p →
    (∀ i j x, p i x → p j x → i = j) →
    mass (fun x => ∃ n, p n x) = ∑' n, mass (p n)

theorem vtest {f : α → R M} (hf : V A (fun x => real (f x).val)) {p : R M → Prop}
    (hp : D (Re Z) p) : D A (fun x => p (f x)) := hp.comp (r:=f) hf

theorem labelTest (f : Label A) {p} (hp : Pred A p) :
    Pred A (fun a x => p a (f.get a x)) :=
  hp.comp (B:=A.prod (Re Z)) (r:=fun v => (v.1,f.get v.1 v.2)) ((V.fst A (Re Z)).pairing f.graph)

theorem split_pieces {β : Type 1} (T : Splitting Z) (B : Box Z β) (f g : Label B) {p q}
    (hp : Pred B p) (hq : Pred B q) :
    ∃ u v, Pred B u ∧ Pred B v ∧ ∀ a,
      (∀ x, u a x → p a x) ∧ (∀ y, v a y → q a y) ∧
      Same (Z:=Z) (f.get a) (g.get a) (u a) (v a) ∧
      ∀ x y, p a x → q a y → ¬ u a x → ¬ v a y → f.get a x ≠ g.get a y := by
  obtain ⟨h,dh,he⟩ := T.hahn f g hp hq
  have l := labelTest f dh
  have r := labelTest g dh
  obtain ⟨b,db,eb⟩ := T.thin f g (hp.and l) (hq.and r) (fun a => (he a).1)
  obtain ⟨c,dc,ec⟩ := T.thin g f (hq.and r.not) (hp.and l.not) (fun a => (he a).2)
  refine ⟨fun a x => (p a x ∧ h a (f.get a x)) ∨ c a x,
    fun a y => (q a y ∧ ¬ h a (g.get a y)) ∨ b a y,
    (hp.and l).or dc,(hq.and r.not).or db,fun a => ?_⟩
  refine ⟨fun x t => t.elim And.left (fun k => ((ec a).1 x k).1),
    fun x t => t.elim And.left (fun k => ((eb a).1 x k).1),?_,?_⟩
  · intro w hw
    have tf := vtest (f:=f.get a) (vpoint (p:=fun t => f.get t.1 t.2) f.graph a) hw
    have tg := vtest (f:=g.get a) (vpoint (p:=fun t => g.get t.1 t.2) g.graph a) hw
    have left := T.add ((atPoint (hp.and l) a).and tf) ((atPoint dc a).and tf)
      (fun x i j => ((ec a).1 x j.1).2 i.1.2)
    have right := T.add ((atPoint (hq.and r.not) a).and tg) ((atPoint db a).and tg)
      (fun x i j => i.1.2 ((eb a).1 x j.1).2)
    simp only [or_and_right]
    exact left.trans (((congrArg₂ (· + ·) ((eb a).2 w hw) ((ec a).2 w hw).symm).trans
      (add_comm _ _)).trans right.symm)
  · intro x y hx hy u v e
    have k : ¬ h a (f.get a x) := fun h' => u (.inl ⟨hx,h'⟩)
    exact v (.inl ⟨hy,e ▸ k⟩)

end IU223.Alt
