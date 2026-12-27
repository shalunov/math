import DGNativeProtectBudget
namespace ToralAbC.Nested.Descent.Shift.Paired.Native
open Symbolic Decoration
open Nested.DualGauge
open scoped Classical
noncomputable section

variable (T : Trees) (e : Tolerances)
local notation "q" => widthAt T e
local notation "L" => copies T e

abbrev ActualShell (n : Nat) := ReflectedShell (q n) (Twist.blocks n (q n)) (actual T e n).c.val (L n)
abbrev ActualProtected (n : Nat) :=
  ReflectedCopyIx (q n) (Twist.blocks n (q n)) (actual T e n).c.val (L n) (q n)

theorem actual_count_factor (n : Nat) :
    q (n+1) = q n * Twist.blocks n (q n) * (actual T e n).c.val * L n * q n := by
  change (angleAt T e (n+1)).q = _
  rw [next_q]
  change Twist.blocks n (q n) * (actual T e n).c.val * L n * q n * q n = _
  ac_rfl

def actualProtectedMap (n : Nat) : ActualProtected T e n ↪ Fin (q (n+1)) :=
  (actualReflectedEmbed T e n).trans (finCongr (actual_count_factor T e n).symm).toEmbedding

def liftProtected (n : Nat) (P : Fin (q n) → Prop) (i : Fin (q (n+1))) : Prop :=
  ∃ z : ActualProtected T e n, actualProtectedMap T e n z = i ∧ P z.2.2.2.2

theorem liftProtected_at_map (n : Nat) (P : Fin (q n) → Prop) (z : ActualProtected T e n) :
    liftProtected T e n P (actualProtectedMap T e n z) ↔ P z.2.2.2.2 := by
  constructor
  · rintro ⟨y,h,hy⟩
    exact (actualProtectedMap T e n).injective h ▸ hy
  · intro h
    exact ⟨z,rfl,h⟩

def failCount {N : Nat} (P : Fin N → Prop) : Nat :=
  (Finset.univ.filter fun i : Fin N => ¬ P i).card

theorem fail_lift_count (n : Nat) (P : Fin (q n) → Prop) (hl : 5 ≤ L n) :
    failCount (liftProtected T e n P) ≤
      q n * Twist.blocks n (q n) * (actual T e n).c.val * 5 * q n +
      q n * Twist.blocks n (q n) * (actual T e n).c.val * (L n-5) * failCount P := by
  let rho (m : Fin (q n)) (d : Fin (Twist.blocks n (q n))) :=
    residue n (angleAt T e n) m.val d.val
  have hs (m : Fin (q n)) (d : Fin (Twist.blocks n (q n))) :
      rho m d ≤ q n := Nat.le_of_lt (Nat.mod_lt _ (angleAt T e n).pos)
  let eC := finCongr (actual_count_factor T e n).symm
  let Bad (z : Fin (q n * Twist.blocks n (q n) * (actual T e n).c.val * L n * q n)) :=
    ¬ liftProtected T e n P (eC z)
  have he : failCount (liftProtected T e n P) = (Finset.univ.filter Bad).card := by
    apply Finset.card_bij (fun i _ => eC.symm i)
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _,by simpa [Bad] using hi.2⟩
    · intro i _ j _ h
      exact eC.symm.injective h
    · intro z hz
      refine ⟨eC z,?_,eC.symm_apply_apply _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩
  rw [he]
  have hLocal (a : ReflectedShell (q n) (Twist.blocks n (q n)) (actual T e n).c.val (L n)) :
      (Finset.univ.filter fun b : Fin (q n) => Bad (protectedEmbed rho hs (shellCoord (a,b)))).card ≤ failCount P := by
    unfold failCount
    apply le_of_eq
    congr 1
    ext b
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Bad]
    have hz : eC (protectedEmbed rho hs (shellCoord (a,b))) =
        actualProtectedMap T e n (shellCoord (a,b)) := rfl
    rw [hz,liftProtected_at_map]
    rfl
  have H := reflected_protection_error rho hs hl Bad (failCount P) (fun a => by
    convert hLocal a using 1
    congr 1
    ext z
    simp only [Finset.mem_filter])
  convert H using 1
  congr 1
  ext z
  simp only [Finset.mem_filter]

def failFraction {N : Nat} (P : Fin N → Prop) : ℝ := (failCount P : ℝ)/N

theorem fail_lift_fraction (n : Nat) (P : Fin (q n) → Prop) (hl : 5 ≤ L n) :
    failFraction (liftProtected T e n P) ≤ 5/(L n:ℝ)+failFraction P := by
  let M := q n * Twist.blocks n (q n) * (actual T e n).c.val
  let r := q n
  let l := L n
  let b := failCount P
  have hr : 0 < (r:ℝ) := by exact_mod_cast (angleAt T e n).pos
  have hl' : 0 < (l:ℝ) := by exact_mod_cast (show 0<l by omega)
  have hm : 0 < (M:ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (angleAt T e n).pos
      (Nat.mul_pos (Nat.pow_pos (by decide)) (angleAt T e n).pos)) (actual T e n).c.property
  have hN : (q (n+1):ℝ) = (M:ℝ)*(l:ℝ)*(r:ℝ) := by
    exact_mod_cast actual_count_factor T e n
  have hc : (failCount (liftProtected T e n P):ℝ) ≤ (M:ℝ)*5*(r:ℝ)+(M:ℝ)*(l-5:Nat)*(b:ℝ) := by
    exact_mod_cast fail_lift_count T e n P hl
  change (failCount (liftProtected T e n P):ℝ)/(q (n+1):ℝ) ≤ 5/(l:ℝ)+(b:ℝ)/r
  rw [hN,div_le_iff₀ (by positivity)]
  have hsub : ((l-5 : Nat):ℝ) ≤ l := by exact_mod_cast (Nat.sub_le l 5)
  calc
    _ ≤ (M:ℝ)*5*r + M*(l-5:Nat)*b := hc
    _ ≤ (M:ℝ)*5*r + M*l*b := by gcongr
    _ = _ := by field_simp

def protectedInterval (lo : Nat) (P : Fin (q lo) → Prop) :
    ∀ d : Nat, Fin (q (lo+d)) → Prop
  | 0 => P
  | d+1 => liftProtected T e (lo+d) (protectedInterval lo P d)

theorem fail_interval_fraction (lo : Nat) (P : Fin (q lo) → Prop) (d : Nat)
    (h : ∀ n≥lo, 5 ≤ L n) :
    failFraction (protectedInterval T e lo P d) ≤
      failFraction P + ∑ i ∈ Finset.range d, 5/(L (lo+i):ℝ) := by
  induction d with
  | zero => simp [protectedInterval]
  | succ d ih =>
    rw [Finset.sum_range_succ]
    change failFraction (liftProtected T e (lo+d) (protectedInterval T e lo P d)) ≤ _
    have ha := fail_lift_fraction T e (lo+d) (protectedInterval T e lo P d) (h _ (by omega))
    linarith

end
end ToralAbC.Nested.Descent.Shift.Paired.Native
