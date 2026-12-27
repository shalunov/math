import DDNativeCyclic

namespace ToralAbC.Nested.Descent.Shift.Paired.Native

variable {A : Type}

theorem offset_copy_bound {q l s : Nat}
    (hs : s ≤ q) (v : Fin (l-1)) (t : Fin q) :
    q-s+v.val*q+t.val < l*q := by
  have hl : 1 ≤ l := by have hv := v.isLt; omega
  have hh := digit_bound v.isLt t.isLt
  have ht : (l-1)*q+q = l*q := by
    rw [←Nat.succ_mul]
    congr
    omega
  omega

theorem block_copy_get (begin ending : A) (w : List A) {q l s : Nat}
    (hw : w.length = q) (v : Fin (l-1)) (t : Fin q) :
    (blockRaw begin ending q l s w)[q-s+v.val*q+t.val]? = w[t.val]? := by
  unfold blockRaw
  rw [List.getElem?_append_right (by rw [List.length_replicate]; omega)]
  rw [List.length_replicate,show q-s+v.val*q+t.val-(q-s) = v.val*q+t.val by omega]
  have hv := digit_bound v.isLt t.isLt
  rw [List.getElem?_append_left (by rwa [repeatRaw_length,hw])]
  rw [get_repeatRaw _ _ _ (by rwa [hw]),hw]
  rw [show v.val*q+t.val = t.val+v.val*q by omega, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt t.isLt]

theorem parent_copy_get {M B C : Nat} (begin ending : A) {q l : Nat}
    (rho : Fin M → Fin B → Nat) (w : Fin B → Fin C → List A)
    (hw : ∀ d z, (w d z).length = q) (hs : ∀ m d, rho m d ≤ q)
    (m : Fin M) (d : Fin B) (z : Fin C) (v : Fin (l-1)) (t : Fin q) :
    (parentRaw begin ending q l rho w)[cellBase q l m d z + (q-rho m d+v.val*q+t.val)]? = (w d z)[t.val]? := by
  have hl : 1 ≤ l := by have hv := v.isLt; omega
  rw [parentRaw_get begin ending rho w hw hl hs m d z (offset_copy_bound (hs m d) v t)]
  exact block_copy_get begin ending _ (hw d z) v t

end ToralAbC.Nested.Descent.Shift.Paired.Native

namespace ToralAbC.Symbolic.Decoration
open ToralAbC.Nested.Descent.Shift.Paired.Native

theorem twist_contains_each_old_copy {n c l : Nat} (a : Angle)
    (w : Fin (Twist.blocks n a.q*c) → List Letter)
    (hw : ∀ u, (w u).length = a.q)
    (m : Fin a.q) (d : Fin (Twist.blocks n a.q)) (z : Fin c)
    (v : Fin (l-1)) (t : Fin a.q) :
    (twist n a c l w)[cellBase a.q l m d z +
        (a.q-residue n a m.val d.val+v.val*a.q+t.val)]? =
      (w (finProdFinEquiv (d,z)))[t.val]? := by
  exact parent_copy_get beginMark endMark (fun m d => residue n a m.val d.val)
    (fun d z => w (finProdFinEquiv (d,z))) (fun d z => hw (finProdFinEquiv (d,z)))
    (fun m d => Nat.le_of_lt (Nat.mod_lt _ a.pos)) m d z v t

#print axioms twist_contains_each_old_copy
end ToralAbC.Symbolic.Decoration
