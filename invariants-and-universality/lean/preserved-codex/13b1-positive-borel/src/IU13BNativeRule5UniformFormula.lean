import IU13BNativeRule5UniformRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 35000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.RankClock.Rule5.Frame.Uniform
open Scope
variable {V : ZFCModel.{0}} {P Raw k X F Nm Var Global : V.obj}
theorem uVariable (vars : Variables V Var Nm Global) {i : V.obj} (iw : V.mem i V.omega) :
    Across V Var Nm Global (fun g => V.app g i) (fun j => j = i) := by
  obtain ⟨t,tw,v,n,a⟩ := vars i iw
  refine ⟨t,tw,?_,fun j _ h => (v j).mp h⟩
  intro _ g gm x
  constructor
  · rintro (⟨j,h,b⟩|b|b)
    · rw [(v j).mp h] at b
      exact (map_at gm b).symm
    · exact (n _ b).elim
    · exact (a _ b).elim
  · rintro rfl
    exact .inl ⟨_,(v _).mpr rfl,(gm.2 _ iw).2⟩

theorem uConstant {a : V.obj} (c : Constant V Var Nm Global a) :
    Across V Var Nm Global (fun _ => a) (fun _ => False) := by
  obtain ⟨t,tw,n,r⟩ := c
  exact ⟨t,tw,fun _ _ _ x => ⟨fun z => z.elim (fun ⟨_,p,_⟩ => (n _ p).elim) (r x).mp,
    fun z => .inr ((r x).mpr z)⟩,fun _ _ h => n _ h⟩

theorem forAll (R : Family V P Raw k X F Nm Var Global)
    {T : V.obj → V.obj → Prop} {D A : V.obj → Prop} (a : Uniformly V Raw k X F Nm T D)
    (B : V.obj → V.obj → V.obj → Prop)
    (sem : ∀ U S, V.atPair X U S → ∀ g, V.Map g V.omega U → ∀ x, V.mem x U → ∀ f, V.Map f V.omega U →
      Shift V g f x → (T U f ↔ B U g x)) (free : ∀ j, V.mem j V.omega → D (V.succ j) → A j) :
    Uniformly V Raw k X F Nm (fun U g => ∀ x, V.mem x U → B U g x) A := by
  apply (many_all R a).change _ free
  intro U S us g gm
  refine forall_congr' (fun x => imp_congr_right (fun xu => ⟨?_,?_⟩))
  · rintro ⟨f,fm,s,u⟩
    exact (sem U S us g gm x xu f fm s).mp u
  · intro b
    obtain ⟨f,fm,s⟩ := shift_exists gm xu
    exact ⟨f,fm,s,(sem U S us g gm x xu f fm s).mpr b⟩

theorem uSlot (vars : Variables V Var Nm Global) {d : V.obj} (dw : V.mem d V.omega)
    {b : Slot V} (ok : b.ok Var Nm Global d) :
    Across V Var Nm Global (fun g => b.read g) (fun j => V.mem j d) := by
  cases b with
  | bound i =>
    obtain ⟨t,tw,r,f⟩ := uVariable vars (V.omega_ord.1 _ dw i ok)
    exact ⟨t,tw,r,fun j jw h => (f j jw h).symm ▸ (show V.mem i d from ok)⟩
  | name x =>
    obtain ⟨t,tw,r,f⟩ := uConstant (show Constant V Var Nm Global x from ok)
    exact ⟨t,tw,r,fun j jw h => (f j jw h).elim⟩

theorem many_formula (R : Family V P Raw k X F Nm Var Global)
    (vars : Variables V Var Nm Global) (φ : Formula) {d : V.obj} (dw : V.mem d V.omega)
    (r : Nat → Slot V) (ok : ∀ i, (r i).ok Var Nm Global d) :
    Uniformly V Raw k X F Nm
      (fun U g => sharpClassSat V.mem (fun y => V.mem y U) (fun i => (r i).read g) φ)
      (fun j => V.mem j d) := by
  induction φ generalizing d r with
  | eq i j =>
    exact (many_atom R (uSlot vars dw (ok i)) (uSlot vars dw (ok j)) true).change
      (fun _ _ _ _ _ => Iff.rfl) (fun _ _ h => h.elim id id)
  | mem i j =>
    exact (many_atom R (uSlot vars dw (ok i)) (uSlot vars dw (ok j)) false).change
      (fun _ _ _ _ _ => Iff.rfl) (fun _ _ h => h.elim id id)
  | bot => exact (many_bot R).change (fun _ _ _ _ _ => Iff.rfl) (fun _ _ h => h.elim)
  | imp a b ia ib =>
    exact (many_imp R (ia dw r ok) (ib dw r ok)).change
      (fun _ _ _ _ _ => Iff.rfl) (fun _ _ h => h.elim id id)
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
    refine forAll R (ih (V.laws.infinity.1.2 _ dw) s sok)
      (fun U g x => sharpClassSat V.mem (fun y => V.mem y U)
        (push x (fun i => (r i).read g)) p) ?_ (fun _ _ h => pred_lt dw h)
    intro U S us g gm x xu f fm sh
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

theorem many_constant_formula (R : Family V P Raw k X F Nm Var Global)
    (vars : Variables V Var Nm Global) (φ : Formula) {x : V.obj}
    (cx : Constant V Var Nm Global x) :
    Uniformly V Raw k X F Nm
      (fun U _ => sharpClassSat V.mem (fun y => V.mem y U) (V.env x) φ)
      (fun _ => False) :=
  (many_formula R vars φ V.laws.infinity.1.1 (fun _ => .name x) (fun _ => cx)).change
    (fun _ _ _ _ _ => Iff.rfl) (fun _ _ h => V.laws.empty_spec _ h)

variable {T T' : V.obj → V.obj → Prop} {D D' : V.obj → Prop}

theorem many_not (R : Family V P Raw k X F Nm Var Global)
    (a : Uniformly V Raw k X F Nm T D) :
    Uniformly V Raw k X F Nm (fun U g => ¬ T U g) D :=
  (many_imp R a (many_bot R)).change (fun _ _ _ _ _ => Iff.rfl)
    (fun _ _ h => h.elim id False.elim)

theorem many_and (R : Family V P Raw k X F Nm Var Global)
    (a : Uniformly V Raw k X F Nm T D) (b : Uniformly V Raw k X F Nm T' D') :
    Uniformly V Raw k X F Nm (fun U g => T U g ∧ T' U g) (fun j => D j ∨ D' j) :=
  (many_not R (many_imp R a (many_not R b))).change (fun _ _ _ _ _ =>
    ⟨fun h => ⟨Classical.byContradiction (fun n => h (fun x _ => n x)),
        Classical.byContradiction (fun n => h (fun _ y => n y))⟩,
      fun h k => k h.1 h.2⟩) (fun _ _ h => h)


end IU13B1.RankClock.Rule5.Frame.Uniform
