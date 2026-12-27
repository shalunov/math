import PTWindow

/-! Flatten the occurrence roster in the order used by the physical trimming operation. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthTwo
open Rule Spacer Replacement Feldman Finset DepthOne
open scoped Classical

open Decoration
variable {N C q l n : ℕ} {A : Type}

theorem product_list (f : Fin (N*C) → A) :
    (cat fun d : Fin N => List.ofFn fun i : Fin C => f (finProdFinEquiv (d,i))) =
      List.ofFn f := by
  unfold cat
  rw [List.ofFn_mul f]
  congr 1
  apply congrArg List.ofFn
  funext d
  apply congrArg List.ofFn
  funext i
  apply congrArg f
  apply Fin.ext
  rw [finProdFinEquiv_apply_val]
  dsimp
  rw [Nat.mul_comm, Nat.add_comm]

theorem unpack (f : Fin N → Fin C → A) :
    (cat fun i => List.ofFn (f i)) =
      List.ofFn (fun z : Fin (N*C) => f z.divNat z.modNat) := by
  rw [← product_list (fun z : Fin (N*C) => f z.divNat z.modNat)]
  apply congrArg cat
  funext i
  apply congrArg List.ofFn
  funext r
  exact congrArg (fun p : Fin N × Fin C => f p.1 p.2)
    (finProdFinEquiv.symm_apply_apply (i,r)).symm

theorem roster_map (lab : Fin (Twist.blocks n q * C) → A) :
    (roster n q C l).map (fun z => lab (sourceIndex z)) =
      List.ofFn (fun z : Fin (q * (Twist.blocks n q * C * (l-1))) =>
        lab z.modNat.divNat) := by
  have he : (roster n q C l).map (fun z => lab (sourceIndex z)) =
      cat fun _ : Fin q => cat fun d : Fin (Twist.blocks n q) => cat fun i : Fin C =>
        List.ofFn fun _ : Fin (l-1) => lab (finProdFinEquiv (d,i)) := by
    simp only [roster, cat, List.map_flatten, List.map_ofFn, Function.comp_def, sourceIndex]
  rw [he]
  simp only [paired_cat (fun i => List.ofFn fun _ : Fin (l-1) => lab i),
    unpack (fun i (_ : Fin (l-1)) => lab i)]
  exact unpack (fun (_ : Fin q) (z : Fin (Twist.blocks n q * C * (l-1))) => lab z.divNat)

theorem crop_get {u : List A} {a b : ℕ} (f : Fin N → A) (h : u = crop (List.ofFn f) a b)
    (i : Fin u.length) : ∃ z : Fin N, z.val = a + i.val ∧ u.get i = f z := by
  subst u
  have hi := i.isLt.trans_le ((crop_length (List.ofFn f) a b).le.trans (min_le_left ..))
  have he := crop_at (List.ofFn f) a b _ hi
  rw [List.getElem?_eq_getElem i.isLt] at he
  obtain ⟨hz,hh⟩ := List.getElem?_eq_some_iff.mp he
  have hz' : a + i.val < N := hz.trans_eq List.length_ofFn
  refine ⟨⟨_,hz'⟩,rfl,?_⟩
  rw [List.getElem_ofFn] at hh
  exact hh.symm

variable {a : Angle}
theorem preword_get (X : Input n a C) (lab : Fin (Twist.blocks n a.q * C) → A)
    (l o t : ℕ) (i : Fin (X.preword lab l o t).length) :
    ∃ j : Fin (Twist.blocks n a.q * C),
      j.val = (jump a.q (X.offset l o) + i.val) / (l-1) % (Twist.blocks n a.q * C) ∧
      (X.preword lab l o t).get i = lab j := by
  have he : X.preword lab l o t = crop
      (List.ofFn (fun z : Fin (a.q * (Twist.blocks n a.q * C * (l-1))) =>
        lab z.modNat.divNat))
      (jump a.q (X.offset l o)) (full a.q (X.offset l o) (X.core l o t).length) := by
    unfold Input.preword Input.complete trim crop
    rw [List.map_take, List.map_drop, roster_map]
  obtain ⟨z,hz,hh⟩ := crop_get _ he i
  refine ⟨z.modNat.divNat,?_,hh⟩
  change z.val % (Twist.blocks n a.q * C * (l-1)) / (l-1) = _
  rw [hz,Nat.mod_mul_left_div_self]
end ToralAbC.Symbolic.DepthTwo
