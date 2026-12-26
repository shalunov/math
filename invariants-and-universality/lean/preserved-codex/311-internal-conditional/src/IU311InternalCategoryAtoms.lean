import IU311InternalOrdinalBank

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400

variable {d u f g : M.obj}

def HasLocalValue (M : Model.{u}) (d u g w x : M.obj) :=
  ∃ U, OpenRel M d u U ∧ M.mem x U ∧
    Residual M d u (fun y => M.mem y U → read M g y = w)

theorem dHasLocalValue {Γ : Type u} {A : Ctx M Γ} {w x : Γ → M.obj}
    (hw : V A w) (hx : V A x) : D A (fun t => HasLocalValue M d u g (w t) (x t)) := by
  unfold HasLocalValue
  apply D.ex
  apply D.and (dOpen (V.const _) (V.const _) (V.last A))
  apply D.and (hx.up.mem (V.last A))
  apply dResidual (V.const _) (V.const _)
  exact ((V.last A.up).mem (V.last A).up).imp (((V.const g).rd (V.last A.up)).eq hw.up.up)

theorem each_value_has_local (bp : MarkedBP M d u) (w : M.obj) :
    Residual M d u (fun x => read M g x = w → HasLocalValue M d u g w x) := by
  have de : D (base M) (fun x => read M g x = w) := by obj311
  obtain ⟨U,o,e⟩ := bp _ de
  exact e.mono fun _ _ iff' he => ⟨U,o,iff'.mp he,e.mono fun _ _ h m => h.mpr m⟩

/-- Internal category atom-capture at one fixed base: an actual
enumerated countable carrier yields local constancy modulo the meager
ideal on a common residual set. No choice of representative patches
over the carrier enters the statement or the proof. -/
theorem countable_values_locally_constant (ad : AD M) (hm : Mark M d u) (fi : Injects M d f)
    (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega) {W : M.obj}
    (hW : Xh M W) (h : Residual M d u (fun x => M.mem (read M g x) W)) :
    Residual M d u (fun x => HasLocalValue M d u g (read M g x) x) := by
  obtain ⟨p,_,r⟩ := hW
  let Q (i x : M.obj) := read M g x = read M p i → HasLocalValue M d u g (read M p i) x
  have dQ : D (base M).up (fun t => Q t.1 t.2) := by
    unfold Q
    apply D.imp _ (dHasLocalValue _ (V.last _))
    all_goals obj311
  let bp := marked_bp_of_AD ad hm fi toN
  have localAll := marked_omegaMeet_of_AD ad hm fi toN Q dQ
    (fun i => each_value_has_local bp (g:=g) (read M p i.v))
  exact (h.and localAll).mono fun x _ hh =>
    let ⟨_,i,eq⟩ := (r (read M g x)).mp hh.1
    eq ▸ hh.2 i eq.symm

end IU311Internal

#print axioms IU311Internal.countable_values_locally_constant
