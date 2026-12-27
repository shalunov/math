import DGNativeTorusJoin
import DDNativeCopyEmbed
namespace ToralAbC.Nested.Descent.Shift.Paired.Native
open Function Set
noncomputable section

abbrev ReflectedCopyIx (M B C l q : Nat) := Fin M × Fin B × Fin C × Fin (l-5) × Fin q

def protectedIx {M B C l q : Nat} (i : ReflectedCopyIx M B C l q) : CopyIx M B C l q :=
  (i.1, i.2.1, i.2.2.1, ⟨i.2.2.2.1.val+2,by have h := i.2.2.2.1.isLt; omega⟩, i.2.2.2.2)

theorem protectedIx_injective {M B C l q : Nat} :
    Injective (protectedIx (M:=M) (B:=B) (C:=C) (l:=l) (q:=q)) := by
  rintro ⟨m,d,c,k,z⟩ ⟨m',d',c',k',z'⟩ hh
  simp only [protectedIx,Prod.ext_iff] at hh ⊢
  obtain ⟨hm,hd,hc,hk,hz⟩ := hh
  have hK : k = k' := by
    apply Fin.ext
    have h := congrArg Fin.val hk
    dsimp at h
    omega
  exact ⟨hm,hd,hc,hK,hz⟩

def protectedEmbed {M B C l q : Nat} (rho : Fin M → Fin B → Nat) (hs : ∀ m d, rho m d ≤ q) :
    ReflectedCopyIx M B C l q ↪ Fin (M*B*C*l*q) :=
  ⟨copyAt rho hs ∘ protectedIx, (copyAt_injective rho hs).comp protectedIx_injective⟩

theorem reflected_copy_count {M B C l q : Nat} (rho : Fin M → Fin B → Nat)
    (hs : ∀ m d, rho m d ≤ q) (hl : 5 ≤ l) :
    Fintype.card {u : Fin (M*B*C*l*q) // u ∉ Set.range (protectedEmbed (C:=C) (l:=l) rho hs)} =
      M*B*C*5*q := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_range, Fintype.card_fin]
  simp only [Fintype.card_prod,Fintype.card_fin]
  have h : M*(B*(C*((l-5)*q))) = M*B*C*(l-5)*q := by ac_rfl
  rw [h]
  have he : (l-5)+5=l := by omega
  have hf : M*B*C*(l-5)*q + M*B*C*5*q = M*B*C*l*q := by
    calc
      _ = M*B*C*((l-5)+5)*q := by ring
      _ = _ := by rw [he]
  omega
open Symbolic Decoration

def actualReflectedEmbed (T : Trees) (e : Tolerances) (n : Nat) :
    ReflectedCopyIx (Nested.DualGauge.angleAt T e n).q
      (Twist.blocks n (Nested.DualGauge.angleAt T e n).q)
      (Nested.DualGauge.actual T e n).c.val (Nested.DualGauge.copies T e n)
      (Nested.DualGauge.angleAt T e n).q ↪
    Fin ((Nested.DualGauge.angleAt T e n).q * Twist.blocks n (Nested.DualGauge.angleAt T e n).q *
      (Nested.DualGauge.actual T e n).c.val * Nested.DualGauge.copies T e n *
      (Nested.DualGauge.angleAt T e n).q) :=
  protectedEmbed (fun m d => residue n (Nested.DualGauge.angleAt T e n) m.val d.val)
    (fun _ _ => Nat.le_of_lt (Nat.mod_lt _ (Nested.DualGauge.angleAt T e n).pos))

theorem actualReflected_bad_count (T : Trees) (e : Tolerances) (n : Nat)
    (hl : 5 ≤ Nested.DualGauge.copies T e n) :
    Fintype.card {u // u ∉ Set.range (actualReflectedEmbed T e n)} =
      (Nested.DualGauge.angleAt T e n).q * Twist.blocks n (Nested.DualGauge.angleAt T e n).q *
      (Nested.DualGauge.actual T e n).c.val * 5 * (Nested.DualGauge.angleAt T e n).q := by
  classical
  exact reflected_copy_count _ _ hl

end
end ToralAbC.Nested.Descent.Shift.Paired.Native
