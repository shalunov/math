import IU4101Reflect
import IU4101Rows
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def ChoiceInside (V : Type u) [Membership V V] :=
  ∀ A : V, (∀ x, x ∈ A → ¬ void x) →
    ∃ f, fam f (el A) ∧ ∀ x y, val f x y → y ∈ x

/-- The two failure tests for a particular code. This quantifies only
over points and truth sets, not quotient injections, fibers or cuts. -/
def Defect (w X B R b C E c T A L M : V) :=
  (∃ x, x ∈ X ∧ ¬ ∃ y, Run w B C c T A L M x y) ∨
  ∃ x z y t, x ∈ X ∧ z ∈ X ∧ Run w B C c T A L M x y ∧
    Run w B C c T A L M z t ∧ ¬ (meet R b x z ↔ rel E c y t)

theorem noDefect (H : ZF V) {w X B R b C E c T A L M Y f : V}
    (ma : Matrix w A) (ml : Matrix w L) (wf : Founded w A)
    (car : ∀ y, y ∈ Y ↔ row C c y) (basic : Basic w Y T)
    (red : Reduction w X B R b C E c T f) (on : OnCode w B T f A L M) :
    ¬ Defect w X B R b C E c T A L M := by
  have run (x y : V) (h : val f x y) : Run w B C c T A L M x y :=
    ⟨(typed red.1 h).2,on x y h⟩
  have bound (x y : V) (hx : x ∈ X) (h : Run w B C c T A L M x y) : val f x y := by
    obtain ⟨z,v⟩ := total red.1 hx
    obtain ⟨s,k,q⟩ := on x z v
    obtain ⟨hy,t,l,r⟩ := h
    have eq := evalAgreement H ma ml wf k l (fun _ _ => Iff.rfl)
    subst t
    have zy := basic.2.2 z y ((car z).mpr (typed red.1 v).2)
      ((car y).mpr hy) (fun i hi => (q i hi).trans (r i hi).symm)
    exact zy ▸ v
  rintro (⟨x,hx,m⟩|⟨x,z,y,t,hx,hz,p,q,m⟩)
  · obtain ⟨y,v⟩ := total red.1 hx
    exact m ⟨y,run x y v⟩
  · exact m (red.2.2 x z y t (bound x y hx p) (bound z t hz q))

/-- A specification for the residual relative-constructibility argument.
A witness must give the membership inclusion, the same height, ladder
and circuit, the *actual* inner tower, and pointwise agreement of the
fixed presentations. No instance or model is postulated. -/
structure Pin (w a lad0 X B R b C E c T A L M : V) where
  U : Type u
  mem : Membership U U
  i : U → V
  u : U
  height : U
  ladderCode : U
  raw : U
  base : U
  ranks : U
  source : U
  codes : U
  eqs : U
  quotients : U
  target : U
  cylinders : U
  carrier : U
  edges : U
  labels : U
  outputs : U
  levels : U
  clash : U

namespace Pin
variable {w a lad0 X B R b C E c T A L M : V}
variable (p : Pin w a lad0 X B R b C E c T A L M)
instance memPin : Membership p.U p.U := p.mem

structure Valid : Prop where
  zf : ZF p.U
  ac : ChoiceInside p.U
  init : Initial p.i
  nat : omega p.u
  ordHeight : ord p.height
  countable : emb (el p.height) (el p.u)
  steps : ladder p.u p.height p.ladderCode
  rows : tower p.u p.height p.ladderCode p.codes p.eqs p.quotients
  below : p.target ∈ p.source
  level : le p.source p.height
  positive : ¬ void p.target
  heightEq : p.i p.height = a
  ladderEq : p.i p.ladderCode = lad0
  natEq : p.i p.u = w
  bEq : p.i p.source = b
  cEq : p.i p.target = c
  eEq : p.i p.edges = A
  lEq : p.i p.labels = L
  mEq : p.i p.outputs = M
  input : ∀ x, x ∈ p.raw → p.i x ∈ X
  inputBasis : ∀ x, x ∈ p.raw → ∀ j, j ∈ p.u →
    (row B (p.i j) (p.i x) ↔ row p.base j x)
  targetBasis : ∀ y, row p.codes p.target y → ∀ j, j ∈ p.u →
    (row T (p.i j) (p.i y) ↔ row p.cylinders j y)
  rawComparison : ∀ x y, x ∈ p.raw → y ∈ p.raw →
    (meet R (p.i p.source) (p.i x) (p.i y) ↔ meet p.ranks p.source x y)
  edges : Matrix p.u p.edges
  labels : Matrix p.u p.labels
  outputs : Matrix p.u p.outputs
  levels : Matrix p.u p.levels
  conflicts : Matrix p.u p.clash
  chart : Dictionary p.u p.levels p.clash p.codes p.target p.cylinders
  chartV : Dictionary w (p.i p.levels) (p.i p.clash) C c T
  domain : ∀ y, y ∈ p.carrier ↔ row p.codes p.target y
  basis : Basic p.u p.carrier p.cylinders

def Bad := Defect p.u p.raw p.base p.ranks p.source p.codes p.eqs p.target
    p.cylinders p.edges p.labels p.outputs

theorem clear (H : ZF V) {Q : V} (ha : ord a)
    (lad : ladder w a lad0) (tw : tower w a lad0 C E Q) (v : Valid p)
    {Y f : V} (wf : Founded w A)
    (car : ∀ y, y ∈ Y ↔ row C c y) (basic : Basic w Y T)
    (red : Reduction w X B R b C E c T f) (on : OnCode w B T f A L M) :
    ¬ p.Bad := by
  have fw : Founded (p.i p.u) (p.i p.edges) := by rw [v.natEq,v.eEq]; exact wf
  have innerle := subOfLe v.ordHeight v.level _ v.below
  have co := towerAbsolute (D := C) (F' := E) (Q' := Q) H v.zf v.init v.rows
    (by rw [v.natEq,v.heightEq,v.ladderEq]; exact tw)
    (by rw [v.natEq,v.heightEq,v.ladderEq]; exact lad)
    (by rw [v.heightEq]; exact ha) (.inl innerle)
  have agrees : Agreement p.i p.u p.raw p.base p.ranks p.source p.codes p.eqs p.target
      p.cylinders X B R C E T :=
    ⟨v.input,co.1,v.inputBasis,v.targetBasis,v.rawComparison,co.2⟩
  obtain ⟨d,r,q,_⟩ := reflectReduction H v.zf v.init (f := f) (Y' := Y) agrees
    v.edges v.labels v.outputs v.levels fw v.chart
    (by rw [v.natEq,v.cEq]; exact v.chartV)
    (by rw [v.cEq]; exact car) (by rw [v.natEq]; exact basic)
    (by rw [v.cEq]; exact red.1)
    (by rw [v.natEq,v.eEq,v.lEq,v.mEq]; exact on)
    (by rw [v.bEq,v.cEq]; exact red.2.2)
  exact noDefect v.zf v.edges v.labels (v.init.foundedDown fw) v.domain v.basis r q
end Pin

/-- Open geometric input. A fixed circuit in the relative choice
universe either fails to name a point or makes a comparison error.
Construction of the pinned choice universe and the internal
Friedman–Stanley argument are not proved here. -/
def RelativeTests (charts : V → V → Prop) (w a lad0 X B R C E : V) :=
  ∀ b c T, le b a → c ∈ b → ¬ void c → charts c T →
  ∀ A L M, Matrix w A → Matrix w L → Matrix w M → Founded w A →
  ∃ p : Pin w a lad0 X B R b C E c T A L M, p.Valid ∧ p.Bad

theorem excludeReverse (H : ZF V) {charts : V → V → Prop} {w a lad0 X B R C E b c : V}
    {Q : V} (ha : ord a) (lad : ladder w a lad0) (tw : tower w a lad0 C E Q)
    (tests : RelativeTests charts w a lad0 X B R C E)
    (ba : le b a) (cb : c ∈ b) (pc : ¬ void c) :
    ¬ ReverseCode charts w X B R C E b c := by
  rintro ⟨Y,T,g,car,basic,chart,r⟩
  obtain ⟨A,L,M,ma,ml,mm,wf,on⟩ := r.2.1
  obtain ⟨p,v,bad⟩ := tests b c T ba cb pc chart A L M ma ml mm wf
  exact p.clear H ha lad tw v wf car basic r on bad
end IU4101
