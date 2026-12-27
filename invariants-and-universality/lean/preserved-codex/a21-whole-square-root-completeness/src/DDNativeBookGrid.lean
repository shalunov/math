import DDNativeTorusGrid
import IUTreeFamily
set_option warningAsError true
namespace ToralAbC.Nested.DualGauge.Native
open ToralAbC
theorem book_core_at_address {A : ℕ → Type} [∀ i, Finite (A i)]
    (B : Book A) (e : Tolerances) (n : ℕ) (w : Word A (n+1)) :
    let U := (B.path e).phase e n
    let D := B.entry e n
    let G := D.instruction.grid e
    let l := ((B.path e).ell e n).val
    ∀ (i : ℕ) (z : Fin G.k.val) (j : Fin G.s.val) (t : ℕ) (_ : t < l*U.a.q)
      (u v : ℝ) (_ : G.inner ((t+u)/(l*U.a.q))) (_ : G.inner v),
      let q := U.a.q
      let k := G.k.val
      let W := l*q
      let P := U.a.p*(k*W)+1
      let Q := k*W*q
      let m := (k*W)*i+z.val*W+t
      let sheet := (m*U.a.p+i)%q
      (((B.path e).step e n).h w).torus (πT ⟨(m : ℝ)*(P/Q)+u/Q, (j.val+v)/G.s.val⟩) =
        πT (shift (((sheet : ℝ)+Twist.offset n q (z.val/D.c.val))/q)
          (G.point (D.instruction.perm w (z,j)) ((t+u)/(l*q)) v)) ∧
      rowLabel (k := G.k.val) (s := U.s.val) (d := D.ratio.val)
        (D.instruction.perm w (z,j)) = D.letters w (z,j) := by
  intro U D G l i z j t ht u v hu hv
  obtain ⟨hI,hR⟩ := B.kernels e n w
  exact ⟨step_core_at_address D.instruction e w _ hI l i z j t ht u v hu hv, hR (z,j)⟩
#print axioms book_core_at_address
end ToralAbC.Nested.DualGauge.Native

