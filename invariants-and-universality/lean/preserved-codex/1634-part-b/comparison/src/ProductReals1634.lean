import Abstract1634
import ProductPower1634
import Faces1634

/-! Countable closure gives a *left* name for an index in the
enumeration of the right-factor real names. This step is needed for
arbitrary targets of the combined forcing. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Borel
open Cardinal EastonGround EastonBV EastonBV.Name IU1631 IU1632 IU1637Cohen
universe u
variable {P : Type u} [Preorder P] {κ : Cardinal.{u}}
variable {B : Type u} [CompleteBooleanAlgebra B]

theorem eq_trans {x y z : RealName B} {p : B} (h : p ≤ equal x y) (k : p ≤ equal y z) :
    p ≤ equal x z := by
  refine le_iInf fun n => le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_)
  · exact (le_inf inf_le_left (le_himp_iff.mp ((h.trans (iInf_le _ n)).trans
      inf_le_left))).trans (le_himp_iff.mp ((k.trans (iInf_le _ n)).trans inf_le_left))
  · exact (le_inf inf_le_left (le_himp_iff.mp ((k.trans (iInf_le _ n)).trans
      inf_le_right))).trans (le_himp_iff.mp ((h.trans (iInf_le _ n)).trans inf_le_right))

theorem eq_rev {x y : RealName B} {p : B} (h : p ≤ equal x y) : p ≤ equal y x :=
  le_iInf fun i => (h.trans (iInf_le _ i)).trans_eq (inf_comm _ _)

theorem eq_refl (x : RealName B) {p : B} : p ≤ equal x x :=
  le_iInf fun _ => le_inf (le_himp_iff.mpr inf_le_right) (le_himp_iff.mpr inf_le_right)

def blend (a : Index B (C κ)) (x : C κ → RealName B) : RealName B :=
  fun n => ⨆ i, a.piece i ⊓ x i n

theorem blend_at (a : Index B (C κ)) (x : C κ → RealName B) (i : C κ) :
    a.piece i ≤ equal (blend a x) (x i) := by
  refine le_iInf fun n => le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr (le_iSup_of_le i le_rfl))
  unfold blend
  rw [inf_iSup_eq]
  refine iSup_le fun j => ?_
  rcases eq_or_ne i j with rfl|hne
  · exact inf_le_right.trans inf_le_right
  · exact (le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
      ((a.apart hne).le_bot.trans bot_le)

theorem blend_congr (a b : Index B (C κ)) (x : C κ → RealName B) :
    a.agree b ≤ equal (blend a x) (blend b x) :=
  iSup_le fun i => eq_trans (inf_le_left.trans (blend_at a x i))
    (eq_rev (inf_le_right.trans (blend_at b x i)))

abbrev Both (P : Type u) [Preorder P] (κ : Cardinal.{u}) := PosetRO (P × Add κ)
abbrev N := C (ℵ₀ : Cardinal.{u})

theorem natAxis : Nonempty (ULift.{u} ℕ ≃ N.{u}) :=
  Cardinal.eq.mp (by rw [mk_uLift,mk_nat,lift_aleph0,mk_ord_toType])

theorem eqBits (e : ULift.{u} ℕ ≃ N.{u}) (x y : N.{u} → B) :
    equal (fun n => x (e ⟨n⟩)) (fun n => y (e ⟨n⟩)) = beq (bitsName x) (bitsName y) := by
  rw [bitsName_eq]
  refine le_antisymm (le_iInf fun i => ?_) (le_iInf fun n => iInf_le _ (e ⟨n⟩))
  obtain ⟨⟨n⟩,rfl⟩ := e.surjective i
  exact iInf_le (fun k => same (x (e ⟨k⟩)) (y (e ⟨k⟩))) n

theorem productSeparated (P : Type u) [Preorder P] (κ : Cardinal.{u}) :
    ∃ r : C κ → RealName (Both P κ), ∀ i j, i ≠ j → equal (r i) (r j) = ⊥ := by
  obtain ⟨e⟩ := natAxis.{u}
  let x (i : C κ) (k : N.{u}) := bit ℵ₀ (i,k)
  refine ⟨fun i n => rightLift P (x i (e ⟨n⟩)),fun i j h => ?_⟩
  have he : (⨅ k, same (x i k) (x j k)) = ⊥ := add_distinct i j h
  have hr (a b : PosetRO (Add κ)) :
      rightLift P (a ⇨ b) = (rightLift P a ⇨ rightLift P b) := by
    rw [himp_eq, himp_eq, ← compl_compl (b ⊔ aᶜ), compl_sup,
      rightLift_compl, rightLift_inf, rightLift_compl, rightLift_compl, rightLift_compl,
      compl_inf, compl_compl, compl_compl]
  have hd := congrArg (rightLift P) he
  simp only [same,rightLift_iInf,rightLift_inf,hr,rightLift_bot] at hd
  refine (eqBits e (rightLift P ∘ x i) (rightLift P ∘ x j)).trans ?_
  rw [bitsName_eq]
  exact hd

theorem productRoster [Nonempty P] (hP : SparseSpectrum.ClosedBelow K1 P)
    (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) :
    ∃ r : C κ → RealName (Both P κ), ∀ x : RealName (Both P κ),
      ∃ a : Index (PosetRO P) (C κ), ∀ i, leftLift (Add κ) (a.piece i) ≤ equal x (r i) := by
  have hcard : #(N.{u} → PosetRO (Add κ)) ≤ κ := by
    rw [mk_arrow, lift_id, lift_id, mk_ord_toType]
    exact (power_le_power_right (add_transfer hκ hp).size).trans_eq hp
  obtain ⟨enc,dec,hdec⟩ := splitCode hcard
  obtain ⟨e⟩ := natAxis.{u}
  let r (i : C κ) (n : ℕ) := rightLift P (dec i (e ⟨n⟩))
  refine ⟨r,fun x => ?_⟩
  let v (i : C κ) := ⨆ p : {p : P // leftLift (Add κ) (condition p) ≤ equal x (r i)},
    condition p.val
  have tot : (⊤ : PosetRO P) ≤ ⨆ i, v i := by
    refine le_of_positive_dense fun p _ => ?_
    let f (k : N.{u}) := x (e.symm k).down
    obtain ⟨q,hq,g,hg⟩ := productRealLocal hP (add_ccc κ) f p
    have hv : leftLift (Add κ) (condition q) ≤ equal x (r (enc g)) := by
      rw [← eqBits e] at hg
      simpa only [f,Equiv.symm_apply_apply,r,hdec,Function.comp_apply] using hg
    exact ⟨q,hq,(condition_le_iff _ _).mp (le_iSup_of_le (enc g)
      (le_iSup_of_le ⟨q,hv⟩ le_rfl))⟩
  have : Nonempty (C κ) := colorNonempty hκ
  obtain ⟨a,ha⟩ := Index.select v tot
  refine ⟨a,fun i => ?_⟩
  have hh := ha i
  rw [top_inf_eq] at hh
  refine (leftLift_mono _ hh).trans ?_
  unfold v
  rw [leftLift_iSup]
  exact iSup_le fun p => p.property

end IU1634.Borel
