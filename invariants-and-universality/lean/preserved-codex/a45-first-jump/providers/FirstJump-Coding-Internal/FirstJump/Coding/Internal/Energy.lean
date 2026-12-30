import FirstJump.Coding.Internal.Weak
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Coding.Internal
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4200
variable {s f : Fn M} {x y r t R : Real M} {n m d i j l k : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}
open IU8114 RR.Internal RR.Internal.Rounding
variable {a b c e p q u z w B : N M} {g h : Fn M}
variable {P Q : N M → Prop} {G : Γ → Fn M}
variable {H : N M → Real M → N M → Fn M}
variable {Z : N M → Real M} {Z' : Γ → N M → Real M}

variable {a₀ b₀ : Fn M}

def quad (f g : Fn M) := fun i => square (distance (f i) (g i))
def mix (f g a b : Fn M) := fun i => plus (times (f i) (a i)) (times (g i) (b i))

theorem quad_in (u : Inside f) (v : Inside g) : Inside (quad f g) := sq_in (dist_in u v)

theorem mix_in (u : Inside f) (v : Inside g) (a : Inside a₀) (b : Inside b₀) :
    Inside (mix f g a₀ b₀) := add_in (mult_in u a) (mult_in v b)

theorem mix_sum (u : Inside f) (v : Inside g) (a : Inside a₀) (b : Inside b₀) (q : N M) :
    accum (mix f g a₀ b₀) (pow q) = cross q f g a₀ b₀ :=
  sum_add (mult_in u a) (mult_in v b) _

theorem polar (u : Inside f) (v : Inside g) (a : Inside a₀) (b : Inside b₀) (q : N M) :
    plus (power q (fun i => plus (f i) (a₀ i)) (fun i => plus (g i) (b₀ i)))
      (ev (cross q f g b₀ a₀)) =
    plus (plus (power q f g) (power q a₀ b₀)) (ev (cross q f g a₀ b₀)) := by
  have l := mix_in u v b a
  have r := mix_in u v a b
  have h := sum_eq (n:=pow q)
    (add_in (quad_in (add_in u a) (add_in v b)) (add_in l l))
    (add_in (add_in (quad_in u v) (quad_in a b)) (add_in r r))
    (fun _ _ => quadratic _ _ _ _)
  rw [sum_add (quad_in (add_in u a) (add_in v b)) (add_in l l),sum_add l l,
    sum_add (add_in (quad_in u v) (quad_in a b)) (add_in r r),
    sum_add (quad_in u v) (quad_in a b),sum_add r r,
    mix_sum u v b a,mix_sum u v a b] at h
  exact h

theorem power_box (u : Inside f) (v : Inside g)
    (a : ∀ i, i < pow q → f i ≤ pow q) (b : ∀ i, i < pow q → g i ≤ pow q) :
    power q f g ≤ volume q := by
  have h := sum_box (b:=square (pow q)) (n:=q) (quad_in u v)
    (fun i l => square_mono (abs_box (a i l) (b i l)))
  rw [square,times_pow] at h
  exact h

theorem power_add (u : Inside f) (v : Inside g) (a : Inside a₀) (b : Inside b₀)
    (t : LowCross q f g a₀ b₀) (l : power q a₀ b₀ ≤ volume q) :
    power q (fun i => plus (f i) (a₀ i)) (fun i => plus (g i) (b₀ i)) ≤
      plus (power q f g) (ev (ev (volume q))) := by
  apply drop_add (a:=ev (cross q f g b₀ a₀))
  rw [comm (ev _),polar u v a b q]
  have h := sum_mono (monoR (power q f g) l) (sum_mono t t)
  refine ll h ?_
  rw [add_swap (cross _ _ _ _ _),← add_assoc,comm _ (plus (cross _ _ _ _ _) _),
    add_assoc (plus (cross _ _ _ _ _) _),add_assoc (power _ _ _)]
  exact monoR _ (monoR _ (monoL _ (leP _ _)))

def budget (q m : N M) := times (ev (ev (volume q))) m

theorem budgetD (q : Num A I) (m : Num A J) : Num A (fun z => budget (I z) (J z)) :=
  let b := volumeD q
  let c := b.add b
  timesD (c.add c) m

theorem power_l1 (u : Inside f) (v : Inside g)
    (e : j = S (S (ev k))) (t : power q f g ≤ budget q (pow j)) :
    stretch (normOne q f g) k ≤ stretch (mass q) j := by
  have z := stretch_mono (ev k) t
  unfold budget at z
  rw [times_comm,times_pow,stretch_swap] at z
  have b : stretch (ev (ev (volume q))) (ev k) = stretch (volume q) j := by
    rw [e,stretch_s,stretch_s]
    unfold ev
    rw [stretch_add,stretch_add]
  rw [b] at z
  have h : stretch (accum (fun i => square (distance (f i) (g i))) (pow q)) (ev k)
      ≤ stretch (stretch (pow q) (plus q j)) (plus q j) := by
    rw [stretch_assoc,stretch_assoc,stretch_swap (stretch (pow q) q) j q]
    exact z
  have r := l1_of_l2 (dist_in u v) h
  rw [stretch_assoc] at r
  exact r

end FirstJump.Coding.Internal
