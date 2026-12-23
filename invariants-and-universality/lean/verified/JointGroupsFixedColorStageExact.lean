module
public import JointGroupsFixedColorPaintExact

@[expose] public section
open scoped Cardinal DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

section Chart
variable {r : ℕ} {a b : Cardinal.{u}} {X : Fin r → Type u} {C : Type u}
variable [∀ i, AddCommGroup (X i)] [AddCommGroup C] {S : ∀ i, AdditiveStages (X i)}
variable (Q : ∀ i, StageCyclicPresentation (X i) (S i) a)
variable (ha : ℵ₀ ≤ a) (hab : a ≤ b) (t : MultilinearMap ℤ X C)

def paintedArrayRequest : Array r a C :=
  fun x => t (fun i => stageNamePoint (Q i) ha (x i))

theorem truePaintedValue_killed (k : ℕ) (j : ∀ i, (Q i).I k) (i : Fin r) :
    ((Q i).ord k (j i) : ℤ) • t (fun i => ((Q i).gen k (j i)).val) = 0 := by
  let x (i : Fin r) : X i := ((Q i).gen k (j i)).val
  have h0 : ((Q i).ord k (j i) : ℤ) • x i = 0 :=
    congrArg Subtype.val ((Q i).gen_killed k (j i))
  have h := t.map_update_smul x i ((Q i).ord k (j i) : ℤ) (x i)
  rw [h0,t.map_update_zero,Function.update_eq_self] at h
  exact h.symm

theorem paintedBank_matches_stages (H : Array r b C) (l : Fin r → Slot a → Slot b)
    (h : ∀ x, H (fun i => l i (x i)) = paintedArrayRequest Q ha t x)
    (k : ℕ) (x : ∀ i, (S i).level k) :
    paintedBankTensor (ha.trans hab) H (fun i => paintEmbedAt (Q i) ha hab (l i) k (x i)) =
      t (fun i => (x i).val) := by
  let B := paintedBankTensor (ha.trans hab) H
  let o (i : Fin r) (j : (Q i).I k) := (Q i).ord k j
  let p (i : Fin r) := ((paintEmbedAt (Q i) ha hab (l i) k).comp ((Q i).iso k).toAddMonoidHom).toIntLinearMap
  let q (i : Fin r) := (((S i).level k).subtype.comp ((Q i).iso k).toAddMonoidHom).toIntLinearMap
  have hform : B.compLinearMap p = t.compLinearMap q := by
    apply finite_multicyclic_ext r (fun i => (Q i).I k) o
    intro j
    let g (i : Fin r) := paintSlotAt (Q i) ha hab (l i) k (j i)
    have hg : (fun i => paintEmbedAt (Q i) ha hab (l i) k ((Q i).gen k (j i))) =
        multicyclicGenerator (fun _ => Prod.snd) g :=
      funext (fun i => by
        rw [paintEmbedAt_on_gen]
        unfold multicyclicGenerator
        exact directSumOf_decidableEq_independent (fun j : Slot b × ℕ => IntCyclic j.2) _ _ _ _)
    change B (fun i => paintEmbedAt (Q i) ha hab (l i) k ((Q i).gen k (j i))) =
      t (fun i => ((Q i).gen k (j i)).val)
    rw [hg]
    change paintedBankTensor (ha.trans hab) H _ = _
    rw [paintedBankTensor_gen]
    let z (i : Fin r) := stageNameSlot (Q i) ha ⟨k,j i⟩
    have hlabel : (fun i => readHostSlot (ha.trans hab) (g i).1) = fun i => l i (z i) :=
      funext (fun i => by
        change readHostSlot (ha.trans hab)
          (headAndIdentitySlot (ha.trans hab) (l i (z i),
            toOrdinalSlots ((Cardinal.mk_ord_toType a).trans_le hab) (z i))) = _
        exact readHostSlot_encodes (ha.trans hab) _ _)
    have hZ : paintedArrayRequest Q ha t z = t (fun i => ((Q i).gen k (j i)).val) :=
      congrArg t (funext (fun i => stageNamePoint_on (Q i) ha k (j i)))
    have hRead : H (fun i => readHostSlot (ha.trans hab) (g i).1) =
        t (fun i => ((Q i).gen k (j i)).val) := (congrArg H hlabel).trans ((h z).trans hZ)
    change (if ∀ i, ((g i).2 : ℤ) • H (fun j => readHostSlot (ha.trans hab) (g j).1) = 0
      then H (fun i => readHostSlot (ha.trans hab) (g i).1) else 0) = _
    have hKill : ∀ i, ((g i).2 : ℤ) • t (fun i => ((Q i).gen k (j i)).val) = 0 :=
      fun i => truePaintedValue_killed Q t k j i
    rw [hRead,ite_eq_left hKill]
  have hp := DFunLike.congr_fun hform (fun i => ((Q i).iso k).symm (x i))
  change B (fun i => paintEmbedAt (Q i) ha hab (l i) k ((Q i).iso k (((Q i).iso k).symm (x i)))) =
    t (fun i => (((Q i).iso k) (((Q i).iso k).symm (x i))).val) at hp
  simpa only [AddEquiv.apply_symm_apply] using hp
end Chart

#print axioms paintedBank_matches_stages
end
end IU.Root.Ch17.JointGroups
