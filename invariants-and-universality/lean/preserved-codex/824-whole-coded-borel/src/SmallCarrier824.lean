import SmallZF824
import IU11121Hull

/-! Universe change for the elementary hull. The equivalence below only
changes its carrier. It makes no claim about external well-foundedness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU11121.Hull
namespace Brief824.Degree.Downward
universe u v
variable {M : Sets.{u}} {X : Type v}

noncomputable def copy (M : Sets.{u}) {X : Type v} (d : X ≃ M.obj) : Sets.{v} where
  obj := X
  mem := fun x y => M.mem (d x) (d y)
  empty := d.symm M.empty
  omega := d.symm M.omega
  pair := fun x y => d.symm (M.pair (d x) (d y))
  sUnion := fun x => d.symm (M.sUnion (d x))
  power := fun x => d.symm (M.power (d x))
  app := fun x y => d.symm (M.app (d x) (d y))
  omegaOne := d.symm M.omegaOne
  omegaTwo := d.symm M.omegaTwo
  K := d.symm M.K

theorem copy_elementary (d : X ≃ M.obj) : Elementary (copy M d) M d := by
  intro p s
  induction p generalizing s with
  | eq i k => exact d.injective.eq_iff.symm
  | mem | bot => exact Iff.rfl
  | imp _ _ a b => exact imp_congr (a _) (b _)
  | all p ih =>
    rw [Formula.holds,Formula.holds]
    constructor
    · intro f x
      obtain ⟨y,rfl⟩ := d.surjective x
      erw [← compose_push d s y]
      exact (ih _).mp (f _)
    · intro f y
      erw [ih,compose_push d s y]
      exact f _

theorem hull_closed (M : Sets.{u}) (d : X ≃ E M) :
    Closed (copy (small M) d) M (fun x => (d x).val) where
  elementary := fun p s => (copy_elementary (M:=small M) d p s).trans (holds M p (d ∘ s))
  empty := congrArg Subtype.val (d.apply_symm_apply (small M).empty)
  omega := congrArg Subtype.val (d.apply_symm_apply (small M).omega)
  pair x y := congrArg Subtype.val (d.apply_symm_apply ((small M).pair (d x) (d y)))
  union x := congrArg Subtype.val (d.apply_symm_apply ((small M).sUnion (d x)))
  power x := congrArg Subtype.val (d.apply_symm_apply ((small M).power (d x)))
  app x y := congrArg Subtype.val (d.apply_symm_apply ((small M).app (d x) (d y)))

theorem small_closed (M : Sets.{u}) :
    ∃ N : Sets.{0}, Countable N.obj ∧ ∃ e : N.obj → M.obj,
      Closed N M e ∧ e N.K = M.K ∧ e N.omegaOne = M.omegaOne ∧ e N.omegaTwo = M.omegaTwo := by
  let _ : Countable (E M) := Set.countable_range (fun c => run M c 0)
  let d := (equivShrink.{0} (E M)).symm
  exact ⟨copy (small M) d,d.injective.countable,_,hull_closed M d,
    congrArg Subtype.val (d.apply_symm_apply (small M).K),
    congrArg Subtype.val (d.apply_symm_apply (small M).omegaOne),
    congrArg Subtype.val (d.apply_symm_apply (small M).omegaTwo)⟩
end Brief824.Degree.Downward
