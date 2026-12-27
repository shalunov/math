import NTNRows

/-! Cyclic joint distribution, including the wrap-around stripe, with the
same physical width and row count in both history cases. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested
open Symbolic Window

theorem address {D U W : ℕ} (d : Fin D) (u : Fin U) (x : Fin W) :
    (finProdFinEquiv (d,finProdFinEquiv (u,x))).cast (mul_assoc D U W).symm =
      finProdFinEquiv (finProdFinEquiv (d,u),x) := by
  apply Fin.ext
  simp only [Fin.val_cast,finProdFinEquiv_apply_val];ring

theorem cast_segment {D U W W' : ℕ} (h : W = W') (d : Fin D) (u : Fin U) (x : Fin W) :
    (finProdFinEquiv (finProdFinEquiv (d,u),x)).cast (congrArg (D*U * ·) h) =
      finProdFinEquiv (finProdFinEquiv (d,u),x.cast h) := by subst W';rfl

theorem apply_pair {m n : ℕ} {A : Type} (f : Fin m → Fin n → A) (x : Fin m) (y : Fin n) :
    f (finProdFinEquiv (x,y)).divNat (finProdFinEquiv (x,y)).modNat = f x y := by
  exact congrArg (Function.uncurry f) (finProdFinEquiv.symm_apply_apply (x,y))

namespace Sizes
variable (S : Sizes) (h : (2*S.K)^2 = S.B) (p : ℕ)
abbrev C := S.U*width p S.L

def array (child : Bool) (z : S.Row) (i : Fin (S.D*S.C p)) :=
  S.common h p child z (i.cast (mul_assoc S.D S.U (width p S.L)).symm)

theorem flat_array (child : Bool) (z : S.Row) : Flat (S.array h p child z) :=
  (S.common_flat h p child z).reindex (finCongr (mul_assoc S.D S.U (width p S.L)).symm)

theorem square_columns : (S.old*S.old)^2 ∣ S.C p := by
  unfold C
  rw [width_eq]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right S.square_dvd _) _

theorem div_window : 2*S.J*p^2 ∣ S.D*S.C p := by
  unfold C
  rw [width_eq]
  exact ⟨S.L,by unfold J;ring⟩

def readStripe (d : Fin S.D) (c : Fin (S.C p)) := finProdFinEquiv (d,c)

theorem at_window (child : Bool) (z : S.Row) (d : Fin S.D) (u : Fin S.U)
    (x : Fin (width p S.L)) :
    S.array h p child z (S.readStripe p d (finProdFinEquiv (u,x))) =
      S.common h p child z (finProdFinEquiv (finProdFinEquiv (d,u),x)) := by
  unfold readStripe array;rw [address]

theorem window_pair (child : Bool) (z : S.Row) (d : Fin S.D) (u : Fin S.U) :
    Flat fun x : Fin (width p S.L) =>
      (S.array h p child z (S.readStripe p d (finProdFinEquiv (u,x))),
       S.array h p child z (S.readStripe p (finRotate S.D d) (finProdFinEquiv (u,x)))) := by
  let j := finProdFinEquiv (d,u)
  let l := finProdFinEquiv (finRotate S.D d,u)
  have hd (e : Fin S.D) : S.stripe (finProdFinEquiv (e,u)) = e :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (e,u))
  have hp : (S.stripe j).val%2 ≠ (S.stripe l).val%2 := by
    unfold j l;rw [hd,hd];exact Refinement.cyclic S.even
  simp_rw [at_window]
  cases child
  · have he (i : Fin S.D) (x : Fin (width p S.L)) :
        S.common h p false z (finProdFinEquiv (finProdFinEquiv (i,u),x)) =
        S.plainPiece (p := p) z.1 (S.edgeTag h z) (finProdFinEquiv (i,u))
          (x.cast (S.equalWidth p).symm) := by
      change S.stay p z.1 (S.edgeTag h z)
        ((finProdFinEquiv (finProdFinEquiv (i,u),x)).cast
          (congrArg (S.D*S.U * ·) (S.equalWidth p).symm)) = _
      rw [cast_segment,stay]
      exact apply_pair (S.plainPiece (p := p) z.1 (S.edgeTag h z)) _ _
    simp_rw [he]
    exact (S.stay_joint p z.1 (S.edgeTag h z) hp).reindex (finCongr (S.equalWidth p).symm)
  · have he (i : Fin S.D) (x : Fin (width p S.L)) :
        S.common h p true z (finProdFinEquiv (finProdFinEquiv (i,u),x)) =
        S.join z.1 (S.core h z) (S.edgeTag h z) (finProdFinEquiv (i,u))
          ((pack p S.L).symm x) := by
      simp [common,birth,weave,unpack]
    simp_rw [he]
    exact (S.join_joint p z.1 (S.core h z) (S.edgeTag h z) hp).reindex (pack p S.L).symm

theorem cyclic_pair (child : Bool) (z : S.Row) (d : Fin S.D) :
    Flat fun c => (S.array h p child z (S.readStripe p d c),
      S.array h p child z (S.readStripe p (finRotate S.D d) c)) := by
  let f := fun c => (S.array h p child z (S.readStripe p d c),
    S.array h p child z (S.readStripe p (finRotate S.D d) c))
  have hh := flat_rows (f := fun u x => f (finProdFinEquiv (u,x)))
    (S.window_pair h p child z d)
  simpa only [Prod.mk.eta,Equiv.apply_symm_apply] using hh.reindex finProdFinEquiv.symm

end Sizes
end ToralAbC.Nested
