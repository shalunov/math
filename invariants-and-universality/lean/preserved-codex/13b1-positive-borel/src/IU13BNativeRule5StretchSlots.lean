import IU13BNativeScopedCanonicalPackedStrengthNames
import IU13BNativeRule5RegisterFrame
import IU13BNativeRule5RegisterFrameAll

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
open _root_.IU13B1.RankClock.Rule5.Frame
variable {V : ZFCModel.{0}} {P Raw k U S F Nm Var Global Stamp q : V.obj}

def Named (V : ZFCModel.{0}) (U Var Nm Global x : V.obj) :=
  V.mem x U ∧ Constant V Var Nm Global x

theorem emit_retained
    (R : Rows V P Raw k U S F Nm Var Global) (vars : Variables V Var Nm Global)
    (tr : V.isTrans U)
    (st : Named V U Var Nm Global Stamp)
    (ze : Named V U Var Nm Global V.empty) (on : Named V U Var Nm Global V.one)
    {i : V.obj} (iw : V.mem i V.omega) (ii : Named V U Var Nm Global i) :
    Emits V Raw k U S F Nm
      (fun g => Retained V U Stamp V.empty V.one (V.app g V.empty) i (V.app g (V.succ i)))
      (fun j => V.mem j (V.succ (V.succ i))) := by
  let pos : Nat → Slot V := push (.name Stamp) (push (.name V.empty)
    (push (.name V.one) (push (.bound V.empty) (push (.name i) (fun _ => .bound (V.succ i))))))
  have iw' := V.laws.infinity.1.2 _ iw
  have dw := V.laws.infinity.1.2 _ iw'
  have good : ∀ n, (pos n).ok Var Nm Global (V.succ (V.succ i)) := by
    rintro (_|_|_|_|_|n)
    · exact st.2
    · exact ze.2
    · exact on.2
    · change V.mem V.empty (V.succ (V.succ i))
      rcases V.omega_ord.2.2 _ _ V.laws.infinity.1.1 iw' with eq|lt|gt
      · exact (V.mem_succ _ _).mpr (.inr eq)
      · exact below_top lt
      · exact (V.laws.empty_spec _ gt).elim
    · exact ii.2
    · exact at_top V (V.succ i)
  obtain ⟨φ,read⟩ := Retained_code 0 1 2 3 4 5
  apply (emit_formula R vars φ dw pos good).change _ (fun _ _ h => h)
  intro g gm
  exact read V U tr (fun n => (pos n).read g) (by
    rintro (_|_|_|_|_|n)
    · exact st.1
    · exact ze.1
    · exact on.1
    · exact (gm.2 _ V.laws.infinity.1.1).1
    · exact ii.1
    · exact (gm.2 _ iw').1)

theorem emit_retained_prefix
    (R : Rows V P Raw k U S F Nm Var Global) (vars : Variables V Var Nm Global)
    (tr : V.isTrans U)
    (st : Named V U Var Nm Global Stamp)
    (ze : Named V U Var Nm Global V.empty) (on : Named V U Var Nm Global V.one)
    (qw : V.mem q V.omega) (indices : ∀ i, V.mem i q → Named V U Var Nm Global i) :
    Emits V Raw k U S F Nm
      (fun g => ∀ i, V.mem i q →
        Retained V U Stamp V.empty V.one (V.app g V.empty) i (V.app g (V.succ i)))
      (fun j => V.mem j (V.succ q)) := by
  obtain ⟨G,env⟩ := V.map_space V.omega U
  obtain ⟨Z,z⟩ := V.relate q G (push U (push Stamp (push V.empty (V.env V.one))))
    (fun r => ∃ t j x, V.atPair (r 1) (r 4) t ∧ j = V.succ (r 0) ∧ V.atPair (r 1) j x ∧
      Retained V (r 2) (r 3) (r 4) (r 5) t (r 0) x)
    (by unfold Retained ScopedTaggedRead ScopedTaggedSlot; sets16410)
  change V.Rel q G Z (fun i g => ∃ t j x, V.atPair g V.empty t ∧ j = V.succ i ∧
    V.atPair g j x ∧ Retained V U Stamp V.empty V.one t i x) at z
  have eq (i) (iq : V.mem i q) (g) (gm : V.Map g V.omega U) :
      V.atPair Z i g ↔ Retained V U Stamp V.empty V.one (V.app g V.empty) i (V.app g (V.succ i)) := by
    rw [z.2 _ _ iq ((env _).mpr gm)]
    constructor
    · rintro ⟨t,_,x,gt,rfl,gx,h⟩
      rw [map_at gm gt,map_at gm gx]
      exact h
    · exact fun h => ⟨_,_,_,(gm.2 _ V.laws.infinity.1.1).2,rfl,
        (gm.2 _ (V.laws.infinity.1.2 _ (V.omega_ord.1 _ qw _ iq))).2,h⟩
  have all := emit_all_slots R (Z := Z) qw (fun i iq =>
    (emit_retained R vars tr st ze on (V.omega_ord.1 _ qw _ iq) (indices _ iq)).change
      (fun g gm => (eq i iq g gm).symm) (fun _ _ h => h))
  exact all.change (fun g gm =>
    forall_congr' fun i => imp_congr_right (fun iq => eq i iq g gm)) (fun _ _ h => h)

end IU13B1.RankClock.Rule5.Scope
