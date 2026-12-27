import IU222DigitGrid
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


open IU225.PackedProgram
variable {b d p q e i k : Γ → N M} {r : Γ → Real M}

/-- Equal source and target denotes translation by a basis vector.
Otherwise feed the indicated unchanged coordinate into the adder.
Polarity zero adds, polarity one subtracts using the borrow bit. -/
def feed (b d p q : N M) (r : Real M) (j : N M) :=
  if p = q then 0 else bit r (site b d j q)
def ripple (a y e c : N M) := if bx y c = 0 then y else bx a e
def carry (b d p q e : N M) (r : Real M) (j : N M) :=
  iter (if p = q then 1 else 0)
    (fun l z => ripple (bit r (site b d l p)) (feed b d p q r l) e z) j
def delta (b d p q e : N M) (r : Real M) (j : N M) :=
  bx (feed b d p q r j) (carry b d p q e r j)
def output (b d p q e : N M) (r : Real M) (k : N M) :=
  let j := block b d k
  if k = site b d j p then bx (bit r k) (delta b d p q e r j) else bit r k
def shear (b d p q e : N M) (r : Real M) := tape (output b d p q e r)

theorem feedD (a : Num A b) (v : Num A d) (t : Num A p) (s : Num A q)
    (y : RV A r) (u : Num A i) :
    Num A (fun z => feed (b z) (d z) (p z) (q z) (r z) (i z)) :=
  Num.cond (t.eq s) (Num.const 0) (bitD y (siteD a v u s))

theorem rippleD (a : Num A b) (v : Num A d) (t : Num A e) (s : Num A k) :
    Num A (fun z => ripple (b z) (d z) (e z) (k z)) :=
  Num.cond ((v.bx s).eq (Num.const _)) v (a.bx t)

theorem carryD (a : Num A b) (v : Num A d) (t : Num A p) (s : Num A q)
    (w : Num A e) (y : RV A r) (u : Num A i) :
    Num A (fun z => carry (b z) (d z) (p z) (q z) (e z) (r z) (i z)) := by
  let j := (Num.norm (V.last A)).up
  unfold carry
  apply Num.iter (Num.cond (t.eq s) (Num.const 1) (Num.const 0)) u
  exact rippleD (bitD y.up.up (siteD a.up.up v.up.up j t.up.up))
    (feedD a.up.up v.up.up t.up.up s.up.up y.up.up j) w.up.up (Num.norm (V.last _))

theorem outputD (a : Num A b) (v : Num A d) (t : Num A p) (s : Num A q)
    (w : Num A e) (y : RV A r) (u : Num A k) :
    Num A (fun z => output (b z) (d z) (p z) (q z) (e z) (r z) (k z)) := by
  let j := blockD a v u
  exact Num.cond (u.eq (siteD a v j t))
    ((bitD y u).bx ((feedD a v t s y j).bx (carryD a v t s w y j))) (bitD y u)

theorem shearD (a : Num A b) (v : Num A d) (t : Num A p) (s : Num A q)
    (w : Num A e) (y : RV A r) :
    RV A (fun z => shear (b z) (d z) (p z) (q z) (e z) (r z)) :=
  FnV.tape (outputD a.up v.up t.up s.up w.up y.up (Num.norm (V.last _)))

variable (B D P Q E : N M) (R : Real M)

theorem carry_step : Step (fun l z =>
    ripple (bit R (site B D l P)) (feed B D P Q R l) E z) :=
  fun j z => rippleD (bitD (RV.const _) (siteD (Num.const _) (Num.const _) j (Num.const _)))
    (feedD (Num.const _) (Num.const _) (Num.const _) (Num.const _) (RV.const _) j)
    (Num.const _) z

theorem carry_zero : carry B D P Q E R 0 = if P = Q then 1 else 0 :=
  iter_zero _ (carry_step _ _ _ _ _ _)

theorem carry_s (j : N M) : carry B D P Q E R (S j) =
    ripple (bit R (site B D j P)) (feed B D P Q R j) E (carry B D P Q E R j) :=
  iter_succ _ (carry_step _ _ _ _ _ _) _

theorem feedComp : Computes (bit R) (feed B D P Q R) := by
  unfold feed
  by_cases a : P = Q
  · simp only [a,ite_true]; exact Computes.kon _
  simp only [ite_eq_right a]
  exact (TLe.refl R).ap ((baseComp B D _).add (Computes.kon _))

theorem carryComp : Computes (bit R) (carry B D P Q E R) := by
  apply Computes.loop (s:=fun _ l z =>
    ripple (bit R (site B D l P)) (feed B D P Q R l) E z) Computes.ident (Computes.kon _)
  let a := Computes.ident (o:=bit R)
  let i := a.right.left
  let f := (feedComp B D P Q R).ap i
  let v := (TLe.refl R).ap (((baseComp B D _).ap i).add (Computes.kon P))
  exact (f.bx a.right.right).ifz f (v.bx (Computes.kon _))

theorem shear_le (h : 0 < D) : TLe (shear B D P Q E R) R := by
  let j := blockComp h B (bit R)
  let idn := Computes.ident (o:=bit R)
  let v := (TLe.refl R)
  let t := Tests.eq idn (((baseComp B D _).ap j).add (Computes.kon P))
  let g := ((feedComp B D P Q R).ap j).bx ((carryComp B D P Q E R).ap j)
  have u : Computes (bit R) (output B D P Q E R) := by
    apply (Computes.ifz t (v.bx g) v).cong
    intro i
    simp only [output,site,nz,ite_eq_left_iff,delta]
    split
    · next h => exact (ite_eq_left (not_not.mp h)).symm
    · next h => exact (ite_eq_right (fun u => h (fun t => t u))).symm
  exact u.bool.cong fun i => (u.1.bit_tape i).symm

end IU222FO.Decode
