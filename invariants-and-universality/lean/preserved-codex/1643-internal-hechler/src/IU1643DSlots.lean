import IU1643DSelect

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

open Ordinal
abbrev κ₀ := ℵ_ (ω : Ordinal.{0})
abbrev K := Label κ₀
abbrev Grid := ℕ × A
abbrev Guest (D : Book) := Fn D Grid K

def scale : LabelScale κ₀ := (exists_labelScale _).some

def enumeration : ((· < ·) : ℕ → ℕ → Prop) ≃r ((· < ·) : Rank κ₀ → Rank κ₀ → Prop) :=
  (Ordinal.type_eq.mp (by
    change typeLT ℕ = typeLT (Rank κ₀)
    rw [type_nat_lt,type_toType]
    simp [κ₀])).some

def level (y : K) := enumeration.symm (rankAt scale y)

theorem level_le (y : K) {t : ℕ} (h : level y ≤ t) : y ∈ Stage scale (enumeration t) := by
  apply (le_rankAt_bound scale y).trans
  apply scale.monotone
  rcases h.eq_or_lt with e|l
  · rw [← e,level,RelIso.apply_symm_apply]
  · have a : enumeration (level y) < enumeration t := enumeration.map_rel_iff.mpr l
    rw [level,RelIso.apply_symm_apply] at a
    exact a.le

abbrev DataAt (t : ℕ) := Grid × Set (Grid × P × Stage scale (enumeration t))
abbrev Slot := Σ t : ℕ, DataAt t

theorem grid_small : #Grid < κ₀ := by
  rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_nat,label_card,mul_eq_max le_rfl aleph0_lt_aleph_one.le,
    max_eq_right aleph0_lt_aleph_one.le]
  exact aleph_lt_aleph.mpr one_lt_omega0

theorem data_small (hs : κ₀.IsStrongLimit) (t : ℕ) : #(DataAt t) < κ₀ := by
  have h := isSingular_aleph_omega0.{0}.aleph0_le
  have hp : #P < κ₀ := by
    rw [size_order]
    exact isSingular_aleph_omega0.isSuccLimit.succ_lt (aleph_lt_aleph.mpr one_lt_omega0)
  rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_set,mk_prod Grid,Cardinal.lift_id,Cardinal.lift_id,mk_prod P,Cardinal.lift_id,Cardinal.lift_id]
  exact Cardinal.mul_lt_of_lt h grid_small (hs.isStrongPrelimit
    (Cardinal.mul_lt_of_lt h grid_small (Cardinal.mul_lt_of_lt h hp (stage_card_lt h _ _))))

def packing (hs : κ₀.IsStrongLimit) : Slot ↪ K :=
  ((Cardinal.le_def ..).mp (show #Slot ≤ #K by
    rw [mk_sigma,label_card]
    exact (Cardinal.sum_le_mk_mul_iSup _).trans (Cardinal.mul_le_of_le
      isSingular_aleph_omega0.aleph0_le (mk_nat.le.trans isSingular_aleph_omega0.aleph0_le)
      (ciSup_le' fun t => (data_small hs t).le)))).some

variable {D : Book}

def slice (f : Guest D) (t : ℕ) : Set (Grid × P × Stage scale (enumeration t)) :=
  {w | f.val w.1 w.2.1 w.2.2.val}

def tag (hs : κ₀.IsStrongLimit) (f : Guest D) (a : Grid) (t : ℕ) : K :=
  packing hs ⟨t,a,slice f t⟩

theorem shared {hs : κ₀.IsStrongLimit} {f g : Guest D} {a b : Grid} {t u : ℕ}
    (e : tag hs f a t = tag hs g b u) :
    a = b ∧ ∀ z p y, level y ≤ t → f.val z p y → g.val z p y := by
  have eq := (packing hs).injective e
  have h : t = u := congrArg Sigma.fst eq
  subst u
  have d : (a,slice f t) = (b,slice g t) := by
    simpa only [Sigma.mk.injEq,heq_eq_eq,true_and] using eq
  refine ⟨congrArg Prod.fst d,fun z p y l v => ?_⟩
  have he : slice f t = slice g t := congrArg Prod.snd d
  have hmem : (z,p,⟨y,level_le y l⟩) ∈ slice f t := v
  rw [he] at hmem
  exact hmem

end
end InvariantsUniversality.FixedMoving.Decoder
