import IU13BNativeRule5StretchSlots
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
open _root_.IU13B1.RankClock.Rule5.Frame
variable {V : ZFCModel.{0}} {P Raw k U S F Nm Var Global Par Var Stamp q K PowerP Child Masks EncName namedδ δ : V.obj}

structure Dictionary (V : ZFCModel.{0}) (U Var Nm Global Par Stamp q K PowerP Child Masks EncName namedδ δ : V.obj) : Prop where
  om : Named V U Var Nm Global V.omega
  ze : Named V U Var Nm Global V.empty
  on : Named V U Var Nm Global V.one
  par : Named V U Var Nm Global Par
  vr : Named V U Var Nm Global Var
  st : Named V U Var Nm Global Stamp
  qq : Named V U Var Nm Global q
  kk : Named V U Var Nm Global K
  pw : Named V U Var Nm Global PowerP
  ch : Named V U Var Nm Global Child
  ma : Named V U Var Nm Global Masks
  en : Named V U Var Nm Global EncName
  nd : Named V U Var Nm Global namedδ
  dd : Named V U Var Nm Global δ
  indices : ∀ i, V.mem i q → Named V U Var Nm Global i

def OriginalStretch (V : ZFCModel.{0}) (U Par Var Stamp q K PowerP Child Masks EncName namedδ δ h : V.obj) :=
  ∃ t, V.mem t U ∧
    (∀ i, V.mem i q → Retained V U Stamp V.empty V.one t i (V.app h i)) ∧
    BoundMove V U V.omega V.empty V.one Par Var Stamp t q K PowerP Child Masks EncName namedδ δ

theorem emit_bound_move
    (R : Rows V P Raw k U S F Nm Var Global) (vars : Variables V Var Nm Global)
    (tr : V.isTrans U) (names : Dictionary V U Var Nm Global Par Stamp q K PowerP Child Masks EncName namedδ δ) :
    Emits V Raw k U S F Nm
      (fun g => BoundMove V U V.omega V.empty V.one Par Var Stamp (V.app g V.empty) q K PowerP Child Masks EncName namedδ δ)
      (fun j => V.mem j V.one) := by
  let pos : Nat → Slot V
    | 0 => .name V.omega
    | 1 => .name V.empty
    | 2 => .name V.one
    | 3 => .name Par
    | 4 => .name Var
    | 5 => .name Stamp
    | 6 => .bound V.empty
    | 7 => .name q
    | 8 => .name K
    | 9 => .name PowerP
    | 10 => .name Child
    | 11 => .name Masks
    | 12 => .name EncName
    | 13 => .name namedδ
    | _ => .name δ
  have good : ∀ n, (pos n).ok Var Nm Global V.one := by
    rintro (_|_|_|_|_|_|_|_|_|_|_|_|_|_|n)
    · exact names.om.2
    · exact names.ze.2
    · exact names.on.2
    · exact names.par.2
    · exact names.vr.2
    · exact names.st.2
    · exact at_top V V.empty
    · exact names.qq.2
    · exact names.kk.2
    · exact names.pw.2
    · exact names.ch.2
    · exact names.ma.2
    · exact names.en.2
    · exact names.nd.2
    · exact names.dd.2
  obtain ⟨φ,read⟩ := BoundMove_code 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14
  apply (emit_formula R vars φ (V.laws.infinity.1.2 _ V.laws.infinity.1.1) pos good).change _ (fun _ _ h => h)
  intro g gm
  exact read V U tr (fun n => (pos n).read g) (by
    rintro (_|_|_|_|_|_|_|_|_|_|_|_|_|_|n)
    · exact names.om.1
    · exact names.ze.1
    · exact names.on.1
    · exact names.par.1
    · exact names.vr.1
    · exact names.st.1
    · exact (gm.2 _ V.laws.infinity.1.1).1
    · exact names.qq.1
    · exact names.kk.1
    · exact names.pw.1
    · exact names.ch.1
    · exact names.ma.1
    · exact names.en.1
    · exact names.nd.1
    · exact names.dd.1)

theorem compile_stretch
    (R : Rows V P Raw k U S F Nm Var Global) (vars : Variables V Var Nm Global)
    (tr : V.isTrans U) (qw : V.mem q V.omega)
    (names : Dictionary V U Var Nm Global Par Stamp q K PowerP Child Masks EncName namedδ δ) :
    ∃ p, Compiled V Raw U S F Nm q p (OriginalStretch V U Par Var Stamp q K PowerP Child Masks EncName namedδ δ) := by
  have keep := emit_retained_prefix R vars tr names.st names.ze names.on qw names.indices
  have body := emit_bound_move R vars tr names
  have whole := emit_and R keep body
  have deny := universal R (A := fun j => V.mem j q) (emit_not R whole)
    (fun h t => ¬ ((∀ i, V.mem i q → Retained V U Stamp V.empty V.one t i (V.app h i)) ∧
      BoundMove V U V.omega V.empty V.one Par Var Stamp t q K PowerP Child Masks EncName namedδ δ)) (by
        intro h hm t tu g gm sh
        apply not_congr
        rw [map_at gm sh.1]
        exact and_congr (forall_congr' fun i => imp_congr_right fun iq => by
          rw [map_at gm (sh.2 _ (V.omega_ord.1 _ qw _ iq))]) Iff.rfl) (by
        intro j jw edge
        rcases edge with a|b
        · exact pred_lt qw a
        · have u := pred_lt V.laws.infinity.1.1 b
          exact (V.laws.empty_spec _ u).elim)
  apply finish R (D := fun j => V.mem j q) _ (fun _ _ h => h)
  apply (emit_not R deny).change _ (fun _ _ h => h)
  intro h hm
  exact ⟨fun w => Classical.byContradiction (fun n => w (fun t tu p => n ⟨t,tu,p⟩)),
    fun ⟨t,tu,p⟩ w => w t tu p⟩

/-- A literal syntax root in the selected language. Its truth reads
every retained slot of h and the same bounded Stretch test. -/
theorem register_stretch
    (R : Rows V P Raw k U S F Nm Var Global) (vars : Variables V Var Nm Global)
    (tr : V.isTrans U) (qw : V.mem q V.omega)
    (names : Dictionary V U Var Nm Global Par Stamp q K PowerP Child Masks EncName namedδ δ)
    {Names Codes Free C Base : V.obj}
    (prod : V.Product Raw Names Codes) (nm : V.mem Nm Names)
    (scope : ∀ j x, V.atPair Nm j x → V.mem x Base ∨ x = K)
    (lift : ∀ c m, V.mem c Raw → V.mem m Names → ∀ i,
      V.atPair Free (V.ordered c m) i ↔ V.mem i V.omega ∧ V.atPair F c i)
    (lang : ∀ c, V.mem c C ↔
      (V.mem c Codes ∧ ordinaryFrozenLanguagePair V Base K c) ∧ Rule5FreeInPrefix V Free c q) :
    ∃ p, V.mem p C ∧ Rule5FreeInPrefix V Free p q ∧
      ∀ h, V.Map h V.omega U →
        (V.atPair S p h ↔ OriginalStretch V U Par Var Stamp q K PowerP Child Masks EncName namedδ δ h) ∧
        (Rule5RegisteredTest V Free q C S h (register V q p) ↔
          OriginalStretch V U Par Var Stamp q K PowerP Child Masks EncName namedδ δ h) := by
  obtain ⟨p,compiled⟩ := compile_stretch R vars tr qw names
  obtain ⟨pc,pf⟩ := compiled.in_language prod nm scope lift lang
  refine ⟨p,pc,pf,fun h hm => ⟨compiled.2 _ hm,?_⟩⟩
  apply Iff.trans _ (compiled.2 _ hm)
  constructor
  · rintro ⟨p',r,_,_,sat⟩
    exact (registered_iff.mp r).2 ▸ sat
  · exact fun sat => ⟨p,registered V _ _,pc,pf,sat⟩

end IU13B1.RankClock.Rule5.Scope
