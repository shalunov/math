import Bernstein621

open IU16410
namespace IU621
universe u

/-- Cantor points are subsets of the model's own omega. -/
def Cantor (M : Sets.{u}) := M.power M.omega

def EZero (M : Sets.{u}) (x y : M.obj) : Prop :=
  ∃ n, M.mem n M.omega ∧ ∀ j, M.mem j M.omega → ¬ M.mem j n →
    (M.mem j x ↔ M.mem j y)

def EClass (M : Sets.{u}) (x a : M.obj) : Prop :=
  ∀ y, M.mem y a ↔ M.mem y (Cantor M) ∧ EZero M x y

def QuotientZero (M : Sets.{u}) (q : M.obj) : Prop :=
  ∀ a, M.mem a q ↔ ∃ x, M.mem x (Cantor M) ∧ EClass M x a

def ClassOf (M : Sets.{u}) (e x a : M.obj) : Prop :=
  ∀ y, M.mem y a ↔ M.mem y (Cantor M) ∧ M.atPair e x y

def RowClass (M : Sets.{u}) (E i a : M.obj) : Prop :=
  ∃ e, M.atPair E i e ∧ ∃ x, M.mem x (Cantor M) ∧ ClassOf M e x a

def Row (M : Sets.{u}) (E i r : M.obj) : Prop :=
  ∀ a, M.mem a r ↔ RowClass M E i a

def Family (M : Sets.{u}) (k E S : M.obj) : Prop :=
  ∀ a, M.mem a S ↔ ∃ i, M.mem i k ∧ RowClass M E i a

def Tagged (M : Sets.{u}) (k E P d : M.obj) : Prop :=
  ∀ t, M.mem t d ↔ ∃ i a, M.mem i k ∧ RowClass M E i a ∧
    (∃ x, M.mem x a ∧ M.mem x P) ∧ t = M.ordered i a

def Product (M : Sets.{u}) (a b p : M.obj) : Prop :=
  ∀ t, M.mem t p ↔ ∃ x y, M.mem x a ∧ M.mem y b ∧ t = M.ordered x y

structure Relation (M : Sets.{u}) (e : M.obj) : Prop where
  pairs : ∀ t, M.mem t e → ∃ x y, M.mem x (Cantor M) ∧ M.mem y (Cantor M) ∧ t = M.ordered x y
  refl : ∀ x, M.mem x (Cantor M) → M.atPair e x x
  symm : ∀ x y, M.atPair e x y → M.atPair e y x
  trans : ∀ x y z, M.atPair e x y → M.atPair e y z → M.atPair e x z
  small : ∀ x a, M.mem x (Cantor M) → ClassOf M e x a → M.AtMost a M.omega

structure Rows (M : Sets.{u}) (k E : M.obj) : Prop where
  ordinal : M.Ordinal k
  sequence : M.Map E k (M.power (box M (Cantor M) (Cantor M)))
  equiv : ∀ i, M.mem i k → Relation M (M.app E i)

variable {M : Sets.{u}} {k E i j a b e x y S q d p r : M.obj}

theorem ZF.product (h : ZF M) (a b : M.obj) : ∃ p, Product M a b p := by
  have dp : D1 M (fun t => ∃ x y, M.mem x a ∧ M.mem y b ∧ t = M.ordered x y) := by
    intro C t ht
    apply Ctx.ex
    apply Ctx.ex
    exact Ctx.conj (Ctx.mem (Ctx.lift C.head) (Ctx.const _ a))
      (Ctx.conj (Ctx.mem C.next.head (Ctx.const _ b))
        (Ctx.orderedEq h (Ctx.lift (Ctx.lift ht)) (Ctx.lift C.head) C.next.head))
  obtain ⟨p,hp⟩ := h.sep (box M a b) dp
  refine ⟨p,fun t => (hp t).trans ⟨And.right,?_⟩⟩
  rintro ⟨x,y,hx,hy,rfl⟩
  exact ⟨h.in_box hx hy,x,y,hx,hy,rfl⟩

theorem EClass.sub (he : EClass M x a) : M.sub a (Cantor M) :=
  fun y hy => ((he y).mp hy).1

theorem ZF.eClassDef (_h : ZF M) : D2 M (EClass M) := by
  intro C x a hx ha
  unfold EClass EZero
  apply Ctx.all
  refine Ctx.iff (Ctx.mem C.head (Ctx.lift ha))
    (Ctx.conj (Ctx.mem C.head (Ctx.const _ (Cantor M))) ?_)
  apply Ctx.ex
  refine Ctx.conj (Ctx.mem C.next.head (Ctx.const _ M.omega)) ?_
  apply Ctx.all
  have v := C.next.next.head
  exact Ctx.imp (Ctx.mem v (Ctx.const _ M.omega))
    (Ctx.imp (Ctx.neg (Ctx.mem v (Ctx.lift C.next.head)))
      (Ctx.iff (Ctx.mem v (Ctx.lift (Ctx.lift (Ctx.lift hx))))
        (Ctx.mem v (Ctx.lift (Ctx.lift C.head)))))

theorem ZF.zeroQuotient (h : ZF M) : ∃ q, QuotientZero M q := by
  have dp : D1 M (fun a => ∃ x, M.mem x (Cantor M) ∧ EClass M x a) := by
    intro C t ht
    apply Ctx.ex
    exact Ctx.conj (Ctx.mem C.head (Ctx.const _ _)) (h.eClassDef _ _ _ C.head (Ctx.lift ht))
  obtain ⟨q,hq⟩ := h.sep (M.power (Cantor M)) dp
  refine ⟨q,fun a => (hq a).trans ⟨And.right,?_⟩⟩
  rintro ⟨x,hx,ha⟩
  exact ⟨(h.power _ _).mpr ha.sub,x,hx,ha⟩

theorem ZF.makeClass (h : ZF M) (e x : M.obj) : ∃ a, ClassOf M e x a :=
  h.sep (Cantor M) (P := fun y => M.atPair e x y)
    (fun C _ hy => Ctx.edge h (C.const e) (C.const x) hy)

theorem ZF.classDef (h : ZF M) (C : Ctx M) (e x a : C.env → M.obj)
    (he : C.Var e) (hx : C.Var x) (ha : C.Var a) :
    C.Pred (fun t => ClassOf M (e t) (x t) (a t)) := by
  unfold ClassOf
  apply Ctx.all
  exact Ctx.iff (Ctx.mem C.head (Ctx.lift ha))
    (Ctx.conj (Ctx.mem C.head (Ctx.const _ _))
      (Ctx.edge h (Ctx.lift he) (Ctx.lift hx) C.head))

theorem ZF.rowDef (h : ZF M) (E : M.obj) : D2 M (RowClass M E) := by
  intro C i a hi ha
  unfold RowClass
  apply Ctx.ex
  refine Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift hi) C.head) ?_
  apply Ctx.ex
  exact Ctx.conj (Ctx.mem C.next.head (Ctx.const _ _))
    (h.classDef _ _ _ _ (Ctx.lift C.head) C.next.head (Ctx.lift (Ctx.lift ha)))

theorem RowClass.sub (hr : RowClass M E i a) : M.sub a (Cantor M) := by
  obtain ⟨_,_,_,_,hc⟩ := hr
  exact fun t ht => ((hc _).mp ht).1

theorem ZF.row (h : ZF M) (E i : M.obj) : ∃ r, Row M E i r := by
  obtain ⟨r,hr⟩ := h.sep (M.power (Cantor M)) (P := RowClass M E i)
    (fun C _ ha => h.rowDef E C _ _ (C.const i) ha)
  exact ⟨r,fun a => (hr a).trans ⟨And.right,fun g => ⟨(h.power _ _).mpr g.sub,g⟩⟩⟩

theorem ZF.family (h : ZF M) (k E : M.obj) : ∃ S, Family M k E S := by
  have dp : D1 M (fun a => ∃ i, M.mem i k ∧ RowClass M E i a) := by
    intro C a ha
    apply Ctx.ex
    exact Ctx.conj (Ctx.mem C.head (Ctx.const _ k)) (h.rowDef E _ _ _ C.head (Ctx.lift ha))
  obtain ⟨S,hS⟩ := h.sep (M.power (Cantor M)) dp
  refine ⟨S,fun a => (hS a).trans ⟨And.right,?_⟩⟩
  rintro ⟨i,hi,hr⟩
  exact ⟨(h.power _ _).mpr hr.sub,i,hi,hr⟩

theorem ZF.tagged (h : ZF M) (k E P : M.obj) : ∃ d, Tagged M k E P d := by
  have dp : D1 M (fun t => ∃ i a, M.mem i k ∧ RowClass M E i a ∧
      (∃ x, M.mem x a ∧ M.mem x P) ∧ t = M.ordered i a) := by
    intro C t ht
    apply Ctx.ex
    apply Ctx.ex
    have hi := Ctx.lift C.head
    have ha := C.next.head
    refine Ctx.conj (Ctx.mem hi (Ctx.const _ _)) (Ctx.conj (h.rowDef E _ _ _ hi ha)
      (Ctx.conj ?_ (Ctx.orderedEq h (Ctx.lift (Ctx.lift ht)) hi ha)))
    apply Ctx.ex
    exact Ctx.conj (Ctx.mem C.next.next.head (Ctx.lift ha))
      (Ctx.mem C.next.next.head (Ctx.const _ _))
  obtain ⟨d,hd⟩ := h.sep (box M k (M.power (Cantor M))) dp
  refine ⟨d,fun t => (hd t).trans ⟨And.right,?_⟩⟩
  rintro ⟨i,a,hi,hr,hit,rfl⟩
  exact ⟨h.in_box hi ((h.power _ _).mpr hr.sub),i,a,hi,hr,hit,rfl⟩

theorem Rows.read (hr : Rows M k E) (h : ZF M) (hA : RowClass M E i a) :
    ∃ x, M.mem x (Cantor M) ∧ ClassOf M (M.app E i) x a := by
  obtain ⟨e,he,hx⟩ := hA
  rw [(h.map_eval hr.sequence he).2]
  exact hx

theorem Rows.member (hr : Rows M k E) (h : ZF M) (hi : M.mem i k)
    (hA : RowClass M E i a) (hx : M.mem x a) : ClassOf M (M.app E i) x a := by
  obtain ⟨z,_,hz⟩ := hr.read h hA
  have R := hr.equiv _ hi
  have ez := ((hz x).mp hx).2
  intro y
  rw [hz]
  exact and_congr_right fun _ => ⟨R.trans _ _ _ (R.symm _ _ ez),R.trans _ _ _ ez⟩

theorem Rows.unique (hr : Rows M k E) (h : ZF M) (hi : M.mem i k)
    (ha : RowClass M E i a) (hb : RowClass M E i b)
    (hx : M.mem x a) (hy : M.mem x b) : a = b :=
  h.ext _ _ fun y => (hr.member h hi ha hx y).trans (hr.member h hi hb hy y).symm

theorem Rows.inhabited (hr : Rows M k E) (h : ZF M) (hi : M.mem i k)
    (ha : RowClass M E i a) : ∃ x, M.mem x a ∧ M.mem x (Cantor M) := by
  obtain ⟨x,hx,ex⟩ := hr.read h ha
  exact ⟨x,(ex x).mpr ⟨hx,(hr.equiv _ hi).refl _ hx⟩,hx⟩

theorem Rows.cover (hr : Rows M k E) (h : ZF M) (hi : M.mem i k)
    (hx : M.mem x (Cantor M)) : ∃ a, RowClass M E i a ∧ M.mem x a := by
  obtain ⟨a,ha⟩ := h.makeClass (M.app E i) x
  exact ⟨a,⟨_,(hr.sequence.2 i hi).2,x,hx,ha⟩,(ha x).mpr ⟨hx,(hr.equiv _ hi).refl _ hx⟩⟩

end IU621
