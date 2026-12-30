import FirstJump.Internal.Shifted.FinitePairs
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open Reading RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
variable {P Q : Real M → Prop} {n b d l : N M} {r s t u : Real M}


def costly (rev : Bool) (P : Real M → Prop) (b : N M) (x : Real M) :=
  ¬ Thin (part rev P x) b

theorem costlyD (rev : Bool) {H : N M → Real M → Prop}
    (d : ChoiceDef M H) (p : Num A i) (q : Num A j) (a : RV A x) :
    D A (fun z => costly rev (H (i z)) (j z) (x z)) := by
  apply D.neg
  apply D.exR
  let E := RV.view (V.last A)
  apply D.and (boundD E q.up)
  apply allR
  let y := RV.view (V.last A.up)
  exact (d p.up.up (weaveD rev a.up.up y)).imp (openD E.up q.up.up y)

theorem costlyR (rev : Bool) (p : Region M P) (b : N M) :
    Region M (costly rev P b) :=
  fun x => costlyD (H:=fun _ => P) rev (fun _ t => p t) (Num.const 0) (Num.const b) x

theorem costlyL (rev : Bool) (e : Local (ev n) P) (b : N M) : Local n (costly rev P b) :=
  fun _ _ t h l => h (l.sub (fun _ => e _ _ (weave_agree rev t (fun _ _ => rfl))))

theorem finite_lower (rev : Bool) (p : Region M P) (e : Local (ev n) P)
    (u : Thin P (plus b d)) : Thin (costly rev P b) d := by
  obtain ⟨c,h⟩ := coins_at n
  let E := costly rev P b
  have a : Region M E := costlyR rev p b
  have l := costlyL rev e b
  have v : ∀ x, times (pow n) (ind E x) ≤ times (pow b) (rows rev P n x) := by
    intro x
    rw [power_left,power_left]
    by_cases t : E x
    · rw [ind,ite_eq_left t]
      exact le_of_lt ((total _ _).resolve_left (fun w =>
        t (clopen_thin (partR rev p x) (partL rev e x) w)))
    rw [ind,ite_eq_right t,zero_stretch]
    exact zle _
  have m := mass_mono c (scaleM _ (indM a)) (scaleM _ (rowsM rev p n)) v
  unfold Energy.scale at m
  rw [times_mass c _ (indM a),times_mass c _ (rowsM rev p n),
    ind_mass c a (by rw [h];exact l),h,power_left,power_left,← pair_mass rev p e c h] at m
  have y := clopen_price p e u
  rw [stretch_assoc] at y
  have g := ll (stretch_mono d m) y
  rw [stretch_swap,ev,pow,stretch_assoc] at g
  exact clopen_thin a l (cancel_stretch g)

/-- If the sections are uniformly small outside a small exceptional
set then the joint event has small mass. -/
theorem finite_upper (rev : Bool) (p : Region M P) (e : Local (ev n) P)
    (q : Region M Q) (l : Local n Q) (t : Thin Q (S b))
    (u : ∀ x, ¬ Q x → Thin (part rev P x) (S b)) : Thin P b := by
  obtain ⟨c,h⟩ := coins_at n
  have a : Measured (rows rev P n) := rowsM rev p n
  have v (x : Real M) : times (pow (S b)) (rows rev P n x) ≤
      plus (pow n) (times (pow (S b)) (times (pow n) (ind Q x))) := by
    rw [power_left,power_left,power_left]
    by_cases r : Q x
    · rw [ind,ite_eq_left r]
      exact ll (stretch_mono _ (size_le (partR rev p x) n)) (leQ _ _)
    exact ll (clopen_price (partR rev p x) (partL rev e x) (u x r)) (leP _ _)
  have w : Measured (scale (pow (S b)) (scale (pow n) (ind Q))) := scaleM (pow (S b)) (scaleM (pow n) (indM q))
  have m := mass_mono c (scaleM _ a) (plusM (constM (pow n)) w) v
  change Energy.mass c (Energy.scale (pow (S b)) (rows rev P n)) ≤
    Energy.mass c (fun x => plus (constant (pow n) x) (Energy.scale (pow (S b)) (Energy.scale (pow n) (ind Q)) x)) at m
  rw [mass_plus c (constM _) w] at m
  unfold Energy.scale at m
  rw [times_mass c _ a,times_mass c _ (H:=fun x => times (pow n) (ind Q x)) (scaleM (pow n) (indM q))] at m
  have f : Energy.mass c (constant (pow n)) = times (pow n) (pow n) := rfl
  rw [times_mass c _ (indM q),ind_mass c q (by rw [h];exact l),h,
    ← pair_mass rev p e c h,f,power_left,power_left,power_left,power_left,
    stretch_swap (size Q n)] at m
  have y := ll m (sum_mono (refl _) (stretch_mono n (clopen_price q l t)))
  have w₀ : stretch (pow n) n = pow (ev n) := (stretch_assoc 1 _ _).symm
  rw [w₀,stretch_s] at y
  exact clopen_thin p e (cancel_stretch (n:=1) (by
    rw [show (1 : N M) = S 0 from rfl,stretch_s,stretch_zero,stretch_s,stretch_zero]
    exact y))

end FirstJump.Internal.Shifted
