import IU13BNativeRule5RegisterFrameRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.RankClock.Rule5.Frame
variable {V : ZFCModel.{0}} {P Raw k U S F Nm Var Global : V.obj}

/-- The variable dictionary has one unambiguous raw address for each
internal natural, disjoint from both kinds of frozen name. -/
def Variables (V : ZFCModel.{0}) (Var Nm Global : V.obj) :=
  ∀ i, V.mem i V.omega → ∃ t, V.mem t V.omega ∧ (∀ j, V.atPair Var t j ↔ j = i) ∧
    (∀ x, ¬ V.atPair Nm t x) ∧ ∀ x, ¬ V.atPair Global t x

def Constant (V : ZFCModel.{0}) (Var Nm Global a : V.obj) :=
  ∃ t, V.mem t V.omega ∧ (∀ j, ¬ V.atPair Var t j) ∧
    ∀ x, (V.atPair Nm t x ∨ V.atPair Global t x) ↔ x = a

theorem variable_operand (vars : Variables V Var Nm Global) {i : V.obj} (iw : V.mem i V.omega) :
    Operand V U Var Nm Global (fun g => V.app g i) (fun j => j = i) := by
  obtain ⟨t,tw,v,n,a⟩ := vars i iw
  refine ⟨t,tw,?_,fun j _ h => (v j).mp h⟩
  intro g gm x
  constructor
  · rintro (⟨j,h,b⟩|b|b)
    · rw [(v j).mp h] at b
      exact (map_at gm b).symm
    · exact (n _ b).elim
    · exact (a _ b).elim
  · rintro rfl
    exact .inl ⟨_,(v _).mpr rfl,(gm.2 _ iw).2⟩

theorem constant_operand {a : V.obj} (c : Constant V Var Nm Global a) :
    Operand V U Var Nm Global (fun _ => a) (fun _ => False) := by
  obtain ⟨t,tw,n,r⟩ := c
  exact ⟨t,tw,fun _ _ x => ⟨fun z => z.elim (fun ⟨_,p,_⟩ => (n _ p).elim) (r x).mp,
    fun z => .inr ((r x).mpr z)⟩,fun _ _ h => n _ h⟩

theorem shift_exists {g x : V.obj} (gm : V.Map g V.omega U) (xu : V.mem x U) :
    ∃ f, V.Map f V.omega U ∧ Shift V g f x := by
  obtain ⟨f,rel⟩ := V.relate V.omega U (push V.empty (push x (push V.omega (V.env g))))
    (fun s => (s 0 = s 2 ∧ s 1 = s 3) ∨ ∃ i, V.mem i (s 4) ∧
      s 0 = V.succ i ∧ V.atPair (s 5) i (s 1)) (by sets16410)
  change V.Rel V.omega U f (fun i y => (i = V.empty ∧ y = x) ∨
    ∃ j, V.mem j V.omega ∧ i = V.succ j ∧ V.atPair g j y) at rel
  have m := (rel.map (by
    intro i iw
    rcases V.pred i iw with rfl|⟨j,jw,rfl⟩
    · refine ⟨_,xu,.inl ⟨rfl,rfl⟩,?_⟩
      rintro y _ (⟨_,e⟩|⟨k,_,e,_⟩)
      · exact e
      · exact (V.succ_ne k e.symm).elim
    · refine ⟨_,(gm.2 j jw).1,.inr ⟨j,jw,rfl,(gm.2 _ jw).2⟩,?_⟩
      rintro y _ (⟨e,_⟩|⟨k,kw,e,b⟩)
      · exact (V.succ_ne j e).elim
      rw [←V.succ_inj jw kw e] at b
      exact (map_at gm b).symm)).1
  exact ⟨f,m,(rel.2 _ _ V.laws.infinity.1.1 xu).mpr (.inl ⟨rfl,rfl⟩),
    fun i iw => (rel.2 _ _ (V.laws.infinity.1.2 _ iw) (gm.2 i iw).1).mpr
      (.inr ⟨_,iw,rfl,(gm.2 i iw).2⟩)⟩

theorem universal (R : Rows V P Raw k U S F Nm Var Global)
    {T D A : V.obj → Prop} (a : Emits V Raw k U S F Nm T D)
    (B : V.obj → V.obj → Prop)
    (sem : ∀ g, V.Map g V.omega U → ∀ x, V.mem x U → ∀ f, V.Map f V.omega U →
      Shift V g f x → (T f ↔ B g x)) (free : ∀ j, V.mem j V.omega → D (V.succ j) → A j) :
    Emits V Raw k U S F Nm (fun g => ∀ x, V.mem x U → B g x) A := by
  apply (emit_all R a).change _ free
  intro g gm
  refine forall_congr' (fun x => imp_congr_right (fun xu => ⟨?_,?_⟩))
  · rintro ⟨f,fm,s,u⟩
    exact (sem g gm x xu f fm s).mp u
  · intro b
    obtain ⟨f,fm,s⟩ := shift_exists gm xu
    exact ⟨f,fm,s,(sem g gm x xu f fm s).mpr b⟩

/-- At depth d, bound indices are strictly below d. All free inputs to
the source formula are replaced by fixed name operands at depth zero. -/
inductive Slot (V : ZFCModel.{0}) where
  | bound (i : V.obj)
  | name (x : V.obj)

def Slot.up : Slot V → Slot V
  | .bound i => .bound (V.succ i)
  | .name x => .name x
def Slot.read (g : V.obj) : Slot V → V.obj
  | .bound i => V.app g i
  | .name x => x
def Slot.ok (Var Nm Global d : V.obj) : Slot V → Prop
  | .bound i => V.mem i d
  | .name x => Constant V Var Nm Global x

theorem slot_operand (vars : Variables V Var Nm Global) {d : V.obj} (dw : V.mem d V.omega)
    {b : Slot V} (ok : b.ok Var Nm Global d) :
    Operand V U Var Nm Global (fun g => b.read g) (fun j => V.mem j d) := by
  cases b with
  | bound i =>
    obtain ⟨t,tw,r,f⟩ := variable_operand (U := U) vars (V.omega_ord.1 _ dw i ok)
    exact ⟨t,tw,r,fun j jw h => (f j jw h).symm ▸ (show V.mem i d from ok)⟩
  | name x =>
    obtain ⟨t,tw,r,f⟩ := constant_operand (U := U) (show Constant V Var Nm Global x from ok)
    exact ⟨t,tw,r,fun j jw h => (f j jw h).elim⟩

theorem succ_lt {i d : V.obj} (dw : V.mem d V.omega) (hi : V.mem i d) :
    V.mem (V.succ i) (V.succ d) := by
  have sw := V.laws.infinity.1.2 _ (V.omega_ord.1 _ dw _ hi)
  apply (V.mem_succ _ _).mpr
  rcases V.omega_ord.2.2 _ _ sw dw with eq|lt|gt
  · exact .inr eq
  · exact .inl lt
  rcases (V.mem_succ _ _).mp gt with di|rfl
  · exact (not_self V _ (V.omega_ord.2.1 _ dw _ hi _ di)).elim
  exact (not_self V _ hi).elim

theorem pred_lt {i d : V.obj} (dw : V.mem d V.omega) (hi : V.mem (V.succ i) (V.succ d)) :
    V.mem i d := by
  rcases (V.mem_succ _ _).mp hi with lt|eq
  · exact V.omega_ord.2.1 _ dw _ lt _ (succ_here _ _)
  exact eq ▸ succ_here V i

theorem emit_formula (R : Rows V P Raw k U S F Nm Var Global)
    (vars : Variables V Var Nm Global) (φ : Formula) {d : V.obj} (dw : V.mem d V.omega)
    (r : Nat → Slot V) (ok : ∀ i, (r i).ok Var Nm Global d) :
    Emits V Raw k U S F Nm
      (fun g => sharpClassSat V.mem (fun y => V.mem y U) (fun i => (r i).read g) φ)
      (fun j => V.mem j d) := by
  induction φ generalizing d r with
  | eq i j =>
    exact (emit_atom R (slot_operand vars dw (ok i)) (slot_operand vars dw (ok j)) true).change
      (fun _ _ => Iff.rfl) (fun _ _ h => h.elim id id)
  | mem i j =>
    exact (emit_atom R (slot_operand vars dw (ok i)) (slot_operand vars dw (ok j)) false).change
      (fun _ _ => Iff.rfl) (fun _ _ h => h.elim id id)
  | bot => exact (emit_bot R).change (fun _ _ => Iff.rfl) (fun _ _ h => h.elim)
  | imp a b ia ib =>
    exact (emit_imp R (ia dw r ok) (ib dw r ok)).change
      (fun _ _ => Iff.rfl) (fun _ _ h => h.elim id id)
  | all p ih =>
    let s := push (Slot.bound (V:=V) V.empty) (fun i => (r i).up)
    have sok : ∀ i, (s i).ok Var Nm Global (V.succ d) := by
      rintro (_|i)
      · change V.mem V.empty (V.succ d)
        rcases V.omega_ord.2.2 _ _ V.laws.infinity.1.1 dw with eq|lt|gt
        · exact (V.mem_succ _ _).mpr (.inr eq)
        · exact succ_sub _ _ _ lt
        · exact (V.laws.empty_spec _ gt).elim
      change (r i).up.ok Var Nm Global (V.succ d)
      have o := ok i
      cases e : r i with
      | name x =>
        rw [e] at o
        exact o
      | bound j =>
        rw [e] at o
        exact succ_lt dw o
    refine universal R (ih (V.laws.infinity.1.2 _ dw) s sok)
      (fun g x => sharpClassSat V.mem (fun y => V.mem y U)
        (push x (fun i => (r i).read g)) p) ?_ (fun _ _ h => pred_lt dw h)
    intro g gm x xu f fm sh
    have eq : (fun i => (s i).read f) = push x (fun i => (r i).read g) := by
      funext i
      cases i with
      | zero => exact map_at fm sh.1
      | succ i =>
        change (r i).up.read f = (r i).read g
        have o := ok i
        cases e : r i with
        | name x => rfl
        | bound j =>
          rw [e] at o
          exact map_at fm (sh.2 j (V.omega_ord.1 _ dw _ o))
    rw [eq]

theorem emit_constant_formula (R : Rows V P Raw k U S F Nm Var Global)
    (vars : Variables V Var Nm Global) (φ : Formula) {x : V.obj}
    (cx : Constant V Var Nm Global x) :
    Emits V Raw k U S F Nm
      (fun _ => sharpClassSat V.mem (fun y => V.mem y U) (V.env x) φ)
      (fun _ => False) :=
  (emit_formula R vars φ V.laws.infinity.1.1 (fun _ => .name x) (fun _ => cx)).change
    (fun _ _ => Iff.rfl) (fun _ _ h => V.laws.empty_spec _ h)

end IU13B1.RankClock.Rule5.Frame
