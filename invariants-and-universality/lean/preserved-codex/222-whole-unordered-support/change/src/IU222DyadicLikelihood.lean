import IU222ThreeLabels
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Likelihood
set_option maxHeartbeats 10000000
variable {G : M.obj} {T : N M → Real M → N M} {x r s E C : Real M}
    {n k m l b i j a : N M} {f : Fn M} {P Q : Real M → Prop} {X Y : Real M → Real M}


theorem scale_step (a : N M) : pow a < pow (S a) := by
  unfold pow
  rw [stretch_s]
  have h := strictR (pow a) (pow_pos a)
  rwa [p0] at h

theorem thin_ratio (p : Region M P) (q : Region M Q)
    (g : MassLE P Q (pow l) (pow a)) (v : Thin Q (plus b (S (S a)))) :
    Thin P (plus b l) := by
  apply zero_thin p
  apply byContradiction
  intro h
  have c : 1 ≤ units P (plus b l) :=
    Sle.mpr ((zle _).resolve_left (Ne.symm h))
  let z := plus (plus b l) (S (S a))
  have d : pow (S (S a)) ≤ units P z :=
    ll (stretch_mono _ c) (units_refine p _ _).1
  have y := Sle.mpr (tll (units_refine q (plus b (S (S a))) l).2
    (stretch_mono _ (monoS (thin_units q v))))
  rw [add_assoc b, IU823FO.comm (S (S a)) l,← add_assoc] at y
  have w := ll (wt_monoR (pow l) d) (ll (massLE_def.mp g z) (wt_monoR _ y))
  have e : stretch (S (1:N M)) l = pow (S l) := by
    rw [pow,stretch_s,show S (1:N M) = plus 1 1 by rw [show (1:N M) = S 0 from rfl,ps,p0],
      stretch_add]
  rw [e,wt_pow,wt_pow,scaled_pow a] at w
  unfold pow at w
  rw [← stretch_assoc 1,← stretch_assoc 1] at w
  rw [ps,ps,sp] at w
  exact nlt w (scale_step _)

def Over (P : Real M → Prop) (X Y : Real M → Real M) (a l w : N M) (y : Real M) :=
  EventuallyAbove P X Y (digitTest X) (digitQuery 0 l 0 w) (Cyl (tag 0) 0)
    (pow a) (pow l) y

theorem overD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    {a l w : Γ → N M} {z : Γ → Real M} (h : Num A a) (g : Num A l)
    (e : Num A w) (t : RV A z) : D A (fun s => Over P X Y (a s) (l s) (w s) (z s)) :=
  aboveD p x y (digitTests x) (((Num.const 0).cp g).cp ((Num.const 0).cp e)) (Num.const _)
    (stretchD (Num.const 1) h) (stretchD (Num.const 1) g) t

theorem initial_digit (X : Real M → Real M) (l w : N M) (r : Real M) :
    digitTest X (digitQuery 0 l 0 w) r ↔ Cyl (X r) l = w := by
  have e : letters 0 l 0 (X r) = X r := by
    apply Real.by_bit; intro i
    rw [letters_bit,site,base_zero,zp]
  simp only [digitTest,digitQuery,lo_cp,hi_cp,Digit,digitWord,e]

end Likelihood
end IU222FO.Decode
