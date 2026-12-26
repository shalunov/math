import IU841Model

/-! Construction of the arbitrary event of class hits by internal separation. -/
open FirstOrder FirstOrder.Language
namespace IU841
universe u
variable {M : Type u} [Language.graph.Structure M]

namespace Form
variable {α : Type}
def P (p : (α → M) → Prop) := (Set.univ : Set M).Definable Language.graph {v | p v}
def V (x : (α → M) → M) :=
  ∃ t : (Language.graph.withConstants (↥(Set.univ : Set M))).Term α,
    ∀ v, Term.realize v t = x v
variable {p q : (α → M) → Prop} {x y z : (α → M) → M}
theorem varAt (i : α) : V (fun v : α → M => v i) := ⟨Term.var i, fun _ => rfl⟩
theorem param (a : M) : V (fun _ : α → M => a) :=
  ⟨(Language.graph.con (⟨a, Set.mem_univ _⟩ : ↥(Set.univ : Set M))).term, fun _ => rfl⟩
theorem mem (hx : V x) (hy : V y) : P (fun v => E (x v) (y v)) := by
  obtain ⟨t, ht⟩ := hx
  obtain ⟨s, hs⟩ := hy
  let R := (Language.graph.lhomWithConstants (↥(Set.univ : Set M))).onRelation adj
  refine ⟨R.formula₂ t s, Set.ext fun v => ?_⟩
  change E (x v) (y v) ↔ (R.formula₂ t s).Realize v
  rw [Formula.realize_rel₂, ht, hs]
  rfl
theorem equal (hx : V x) (hy : V y) : P (fun v => x v = y v) := by
  obtain ⟨t, ht⟩ := hx
  obtain ⟨s, hs⟩ := hy
  refine ⟨t.equal s, Set.ext fun v => ?_⟩
  change x v = y v ↔ (t.equal s).Realize v
  rw [Formula.realize_equal, ht, hs]
theorem both (hp : P p) (hq : P q) : P (fun v => p v ∧ q v) := Set.Definable.inter hp hq
theorem either (hp : P p) (hq : P q) : P (fun v => p v ∨ q v) := Set.Definable.union hp hq
theorem neg (hp : P p) : P (fun v => ¬ p v) := Set.Definable.compl hp
theorem imp (hp : P p) (hq : P q) : P (fun v => p v → q v) := by
  simp only [imp_iff_not_or]
  exact either (neg hp) hq
theorem equiv (hp : P p) (hq : P q) : P (fun v => p v ↔ q v) := by
  simp only [iff_iff_implies_and_implies]
  exact both (imp hp hq) (imp hq hp)
theorem ex {R : (α → M) → M → Prop}
    (h : P (fun v : α ⊕ Unit → M => R (fun i => v (.inl i)) (v (.inr ())))) :
    P (fun v => ∃ a, R v a) := by
  have r := Set.Definable.exists_of_finite h
  suffices he : {v | ∃ a, R v a} =
      {v | ∃ g : Unit → M, R v (g ())} from by
    unfold P
    rw [he]
    exact r
  ext v
  exact ⟨fun ⟨a,h⟩ => ⟨fun _ => a,h⟩, fun ⟨g,h⟩ => ⟨g (),h⟩⟩
theorem all {R : (α → M) → M → Prop}
    (h : P (fun v : α ⊕ Unit → M => R (fun i => v (.inl i)) (v (.inr ())))) :
    P (fun v => ∀ a, R v a) := by
  have r := Set.Definable.forall_of_finite h
  suffices he : {v | ∀ a, R v a} =
      {v | ∀ g : Unit → M, R v (g ())} from by
    unfold P
    rw [he]
    exact r
  ext v
  exact ⟨fun h g => h (g ()), fun h a => h (fun _ => a)⟩

theorem liftV (hx : V x) : V (fun v : α ⊕ Unit → M => x (fun i => v (.inl i))) := by
  obtain ⟨t, ht⟩ := hx
  refine ⟨t.relabel Sum.inl, fun v => ?_⟩
  rw [Term.realize_relabel]
  exact ht _
theorem upDef (hx : V x) (hy : V y) (hz : V z) :
    P (fun v => up (x v) (y v) (z v)) := by
  unfold up spec
  apply all
  exact equiv (mem (varAt _) (liftV hz))
    (either (equal (varAt _) (liftV hx)) (equal (varAt _) (liftV hy)))
theorem opDef (hx : V x) (hy : V y) (hz : V z) :
    P (fun v => op (x v) (y v) (z v)) := by
  unfold op
  apply ex
  apply ex
  exact both (upDef (liftV (liftV hx)) (liftV (liftV hx)) (varAt _))
    (both (upDef (liftV (liftV hx)) (liftV (liftV hy)) (varAt _))
      (upDef (varAt _) (varAt _) (liftV (liftV hz))))
theorem apDef (hx : V x) (hy : V y) (hz : V z) :
    P (fun v => ap (x v) (y v) (z v)) := by
  unfold ap
  apply ex
  exact both (mem (varAt _) (liftV hx)) (opDef (liftV hy) (liftV hz) (varAt _))
theorem subDef (hx : V x) (hy : V y) :
    P (fun v => sub (x v) (y v)) := by
  unfold sub
  apply all
  exact imp (mem (varAt _) (liftV hx)) (mem (varAt _) (liftV hy))
theorem rectDef (hx : V x) (hy : V y) (hz : V z) :
    P (fun v => Data.rect (x v) (y v) (z v)) := by
  unfold Data.rect
  apply ex
  apply ex
  exact both (apDef (liftV (liftV hx)) (varAt _) (varAt _))
    (both (subDef (varAt _) (liftV (liftV hy))) (subDef (varAt _) (liftV (liftV hz))))
theorem hitDef (d : Data M) (T : M) (hx : V x) (hy : V y) :
    P (fun v => d.hit T (x v) (y v)) := by
  unfold Data.hit
  apply ex
  apply both
  · exact apDef (param _) (varAt _) (liftV hy)
  apply all
  apply all
  exact imp (apDef (param _) (varAt _) (varAt _))
    (imp (neg (equal (varAt _) (param _)))
      (rectDef (varAt _) (liftV (liftV (liftV hx))) (varAt _)))
end Form

variable {d : Data M}

theorem subRefl (x : M) : sub x x := fun _ h => h

theorem subTrans {x y z : M} (h : sub x y) (g : sub y z) : sub x z :=
  fun i hi => g i (h i hi)

theorem Data.ZF.unique {a b : M} {P : M → Prop} (h : d.ZF)
    (ha : spec a P) (hb : spec b P) : a = b :=
  h.ext _ _ fun x => (ha x).trans (hb x).symm

theorem opUnique {x y x' y' p : M} (h : op x y p) (k : op x' y' p) :
    x = x' ∧ y = y' := by
  obtain ⟨a,b,aa,bb,pab⟩ := h
  obtain ⟨c,e,cc,ee,pce⟩ := k
  have xe : E x' a := by
    rcases (pce a).mp ((pab a).mpr (.inl rfl)) with rfl | rfl
    · exact (cc _).mpr (.inl rfl)
    · exact (ee _).mpr (.inl rfl)
  have eq : x' = x := (Or.elim ((aa _).mp xe) id id)
  subst x'
  refine ⟨rfl, ?_⟩
  have hb : y = x ∨ y = y' := by
    have yb : E y b := (bb _).mpr (.inr rfl)
    rcases (pce b).mp ((pab b).mpr (.inr rfl)) with rfl | rfl
    · exact .inl (Or.elim ((cc _).mp yb) id id)
    · exact (ee _).mp yb
  rcases hb with rfl | hh
  · have ye : E y' e := (ee _).mpr (.inr rfl)
    rcases (pab e).mp ((pce e).mpr (.inr rfl)) with rfl | rfl
    · exact (Or.elim ((aa _).mp ye) id id).symm
    · exact (Or.elim ((bb _).mp ye) id id).symm
  · exact hh

theorem apTyped {A B : M → Prop} {f x y : M} (hf : rel A B f)
    (h : ap f x y) : A x ∧ B y := by
  obtain ⟨p, hp, he⟩ := h
  obtain ⟨a,b,ha,hb,hop⟩ := hf p hp
  obtain ⟨rfl,rfl⟩ := opUnique he hop
  exact ⟨ha,hb⟩

theorem apUnique {A B : M → Prop} {f x y z : M} (hf : fn A B f)
    (hy : ap f x y) (hz : ap f x z) : y = z := by
  obtain ⟨hx,h⟩ := apTyped hf.1 hy
  exact (hf.2 x hx).unique ⟨h,hy⟩ ⟨(apTyped hf.1 hz).2,hz⟩

theorem Data.ZF.pairSet (h : d.ZF) (x y : M) : ∃ p, op x y p := by
  obtain ⟨a, ha⟩ := h.pairing x x
  obtain ⟨b, hb⟩ := h.pairing x y
  obtain ⟨p, hp⟩ := h.pairing a b
  exact ⟨p, a, b, ha, hb, hp⟩

theorem Data.ZF.pairUnique (h : d.ZF) {x y a b : M}
    (ha : op x y a) (hb : op x y b) : a = b := by
  obtain ⟨i,j,hi,hj,ha⟩ := ha
  obtain ⟨k,l,hk,hl,hb⟩ := hb
  obtain rfl := h.unique hi hk
  obtain rfl := h.unique hj hl
  exact h.unique ha hb

theorem Data.ZF.graphSet (h : d.ZF) {A B : M} (F : M → M → Prop)
    (df : ∀ {α : Type} {x y : (α → M) → M}, Form.V x → Form.V y →
      Form.P (fun v => F (x v) (y v)))
    (ht : ∀ x y, F x y → E x A ∧ E y B) :
    ∃ H, rel (el A) (el B) H ∧ ∀ x y, ap H x y ↔ F x y := by
  obtain ⟨pair, hp⟩ := h.pairing A B
  obtain ⟨u, hu⟩ := h.union pair
  obtain ⟨s, hs⟩ := h.power u
  obtain ⟨t, ht'⟩ := h.power s
  let G (p : M) : Prop := ∃ x y, F x y ∧ op x y p
  have hg : (Set.univ : Set M).Definable₁ Language.graph {p | G p} := by
    change Form.P (fun v : Fin 1 → M => ∃ x y, F x y ∧ op x y (v 0))
    apply Form.ex
    apply Form.ex
    exact Form.both (df (Form.varAt _) (Form.varAt _))
      (Form.opDef (Form.varAt _) (Form.varAt _) (Form.varAt _))
  obtain ⟨H, hH⟩ := h.separation {p | G p} hg t
  refine ⟨H, ?_, ?_⟩
  · intro p hp'
    obtain ⟨x,y,hxy,hop⟩ := ((hH _).mp hp').2
    exact ⟨x,y,(ht x y hxy).1,(ht x y hxy).2,hop⟩
  · intro x y
    constructor
    · rintro ⟨p,hp',hop⟩
      obtain ⟨i,j,hij,hop'⟩ := ((hH _).mp hp').2
      obtain ⟨rfl,rfl⟩ := opUnique hop hop'
      exact hij
    · intro hxy
      obtain ⟨p,hop⟩ := h.pairSet x y
      refine ⟨p,(hH p).mpr ⟨(ht' _).mpr ?_, x,y,hxy,hop⟩,hop⟩
      obtain ⟨ha,hb⟩ := ht x y hxy
      have hx : E x u := (hu _).mpr ⟨A,(hp _).mpr (.inl rfl),ha⟩
      have hy : E y u := (hu _).mpr ⟨B,(hp _).mpr (.inr rfl),hb⟩
      obtain ⟨i,j,hi,hj,hpij⟩ := hop
      intro a ha'
      apply (hs a).mpr
      intro c hc
      rcases (hpij _).mp ha' with rfl | rfl
      · rcases (hi _).mp hc with rfl | rfl <;> exact hx
      · rcases (hj _).mp hc with rfl | rfl
        · exact hx
        · exact hy

namespace Data
variable {κ : M}

theorem Inputs.hitType (h : d.Inputs κ) {T x y : M}
    (hy : d.hit T x y) : E y d.Y := by
  obtain ⟨_,hp,_⟩ := hy
  exact (apTyped h.quotientMap.1 hp).2

theorem Inputs.sectionSet (h : d.Inputs κ) (T x : M) :
    ∃ a, sub a d.Y ∧ spec a (d.hit T x) := by
  have hd : (Set.univ : Set M).Definable₁ Language.graph {y | d.hit T x y} :=
    Form.hitDef d T (Form.param x) (Form.varAt (0 : Fin 1))
  obtain ⟨a,ha⟩ := h.zf.separation _ hd d.Y
  exact ⟨a, fun i hi => ((ha i).mp hi).1,
    fun y => (ha y).trans ⟨And.right, fun hy => ⟨h.hitType hy,hy⟩⟩⟩

theorem Inputs.hitEvent (h : d.Inputs κ) (T : M) :
    ∃ H, rel (el d.C) (el d.Y) H ∧
      ∀ x y, ap H x y ↔ E x d.C ∧ d.hit T x y :=
  h.zf.graphSet (fun x y => E x d.C ∧ d.hit T x y)
    (fun hx hy => Form.both (Form.mem hx (Form.param _)) (Form.hitDef _ _ hx hy))
    (fun _ _ hxy => ⟨hxy.1,h.hitType hxy.2⟩)

theorem Inputs.eventIntegral (h : d.Inputs κ) (L T K e : M)
    (hs : d.score L K T e) :
    ∃ H, rel (el d.C) (el d.Y) H ∧
      (∀ x y, ap H x y ↔ E x d.C ∧ d.hit T x y) ∧
      d.integral d.C L (fun x => read K (ap H x)) e := by
  obtain ⟨H, hH, hchar⟩ := h.hitEvent T
  obtain ⟨f,hf,hread,hsup⟩ := hs
  refine ⟨H,hH,hchar,f,hf,?_,hsup⟩
  intro x y hx
  have he : ap H x = d.hit T x := funext fun i => propext
    ((hchar x i).trans ⟨And.right, fun h' => ⟨hx,h'⟩⟩)
  change ap f x y ↔ read K (ap H x) y
  rw [he]
  exact hread x y hx
end Data
end IU841
