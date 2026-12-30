import FirstJump.Majorants.Strong
/-! Conditional means as limits of the finite clopen integrals. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Majorants.Internal.L2
universe u
variable {M : Model.{u}}
open Classical RR.Internal Computes Consumer Chart Listing.Lottery Listing.Lottery.Shift Listing.Lottery.Shift.Energy
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {I J K : Γ → N M} {i j k : N M} {X Y : Γ → Real M}
variable {m n x y z w a c h d l r s t p q : N M} {E b U Z α β : Real M} {f g : Fn M}

variable {F H T U : Real M → N M} {P : Real M → Prop} {c : Coins m}


theorem flip_order (c : Coins m) (a : Measured F) (b : Measured H)
    (u : Energy.Window c.width F) (v : Energy.Window c.width H)
    (l : ∀ x, plus (F x) (F (flip i x)) ≤ plus (H x) (H (flip i x))) :
    Energy.mass c F ≤ Energy.mass c H := by
  have r : Measured (fun x => F (flip i x)) := fun x => a (flipD i x)
  have s : Measured (fun x => H (flip i x)) := fun x => b (flipD i x)
  have e := Energy.mass_mono c (F:=fun x => plus (F x) (F (flip i x))) (H:=fun x => plus (H x) (H (flip i x))) (plusM (H:=fun x => F (flip i x)) a r) (plusM (H:=fun x => H (flip i x)) b s) l
  rw [mass_plus c (H:=fun x => F (flip i x)) a r,mass_plus c (H:=fun x => H (flip i x)) b s,flip_mass c a u,flip_mass c b v] at e
  exact ev_cancel e

theorem flip_dot (c : Coins m) (a : Measured F) (b : Measured H) (w : Measured T)
    (u : Energy.Window c.width F) (v : Energy.Window c.width H)
    (t : Energy.Window i T) (d : i ≤ c.width)
    (e : ∀ x, plus (F x) (F (flip i x)) ≤ plus (S (H x)) (S (H (flip i x)))) :
    dot c F T ≤ plus (dot c H T) (Energy.mass c T) := by
  have r : Measured (fun x => times (F x) (T x)) := fun x => timesD (a x) (w x)
  have s : Measured (fun x => plus (times (H x) (T x)) (T x)) :=
    fun x => (timesD (b x) (w x)).add (w x)
  rw [dot,dot,← mass_plus c (F:=fun x => times (H x) (T x)) (fun x => timesD (b x) (w x)) w]
  apply flip_order (i:=i) c r s
  · intro x y l
    dsimp only
    rw [u x y l,t x y (l.mono d)]
  · intro x y l
    dsimp only
    rw [v x y l,t x y (l.mono d)]
  intro x
  rw [t _ _ (flip_near i x),← add_times,← timesS,← timesS,← add_times]
  exact mul_le (e x) _

theorem pair_approx (v : Brackets g) (u : Coherent g) (h i p : N M) (x : Real M) :
    let a := approx g h i p x
    let b := approx g h (S i) p x
    let d := approx g h (S i) p (flip i x)
    ev a ≤ plus (S b) (S d) ∧ plus b d ≤ ev (S a) := by
  have r : Agree x (flip i x) i := fun j t => (flip_near i x j t).symm
  have s : Agree x x i := fun _ _ => rfl
  have d := v.narrow (slot h x (S i)) p
  have l := v.narrow (slot h (flip i x) (S i)) p
  have m := v.narrow (slot h x i) p
  rcases alternatives x i with f|f
  · have y : bit (flip i x) i = 1 := by rw [flip_bit,ite_eq_left rfl,f,other,ite_eq_left rfl]
    have q := u h x x (flip i x) i s r f y
    exact ⟨ll (q.1 p) (sum_mono d l),ll (q.2 p) (sum_mono m m)⟩
  have y : bit (flip i x) i = 0 := by rw [flip_bit,ite_eq_left rfl,f,other,ite_eq_right nz]
  have q := u h x (flip i x) x i r s y f
  dsimp only
  rw [comm (S _),comm (approx g h (S i) p x)]
  exact ⟨ll (q.1 p) (sum_mono l d),ll (q.2 p) (sum_mono m m)⟩

theorem dot_step (c : Coins m) (v : Brackets g) (u : Coherent g) (h p : N M)
    (w : Measured T) (t : Energy.Window i T) (d : S i ≤ c.width) :
    Within (dot c (approx g h i p) T) (dot c (approx g h (S i) p) T) (Energy.mass c T) := by
  have y := ll (.inr (next _)) d
  have a := Energy.extend (approxW g h i p) y
  have b := Energy.extend (approxW g h (S i) p) d
  have j (x) : approx g h i p (flip i x) = approx g h i p x :=
    approxW _ _ _ _ _ _ (flip_near i x)
  constructor
  · apply flip_dot c (approxM v.inside _ _ _) (approxM v.inside _ _ _) w a b t y
    intro x
    rw [j]
    exact (pair_approx v u h i p x).1
  apply flip_dot c (approxM v.inside _ _ _) (approxM v.inside _ _ _) w b a t y
  intro x
  rw [j]
  exact (pair_approx v u h i p x).2

theorem project (c : Coins m) (v : Brackets g) (u : Coherent g) (h p : N M)
    (w : Measured T) (t : Energy.Window d T) (l : d ≤ n) (e : n ≤ c.width) :
    Within (dot c (approx g h d p) T) (dot c (approx g h n p) T) (times n (Energy.mass c T)) := by
  obtain ⟨s,rfl⟩ := apart l
  apply Within.more _ (mul_le (leQ _ _) _)
  apply D.ind (r:=fun s => plus d s ≤ c.width →
    Within (dot c (approx g h d p) T) (dot c (approx g h (plus d s) p) T)
      (times s (Energy.mass c T))) _ _ _ s e
  · let i := Num.norm (V.root M)
    let x := (Num.const d).add i
    have y := dotScalar c (X:=fun n => approx g h n p) (approxS v.inside _ _) w x
    let a := timesD i (Num.const (Energy.mass c T))
    let b := Num.const (A:=base M) (dot c (approx g h d p) T)
    exact (x.le (Num.const _)).imp ((b.le (y.add a)).and (y.le (b.add a)))
  · intro _
    rw [p0,times0,Within,p0]
    exact ⟨refl _,refl _⟩
  intro i z l
  rw [ps] at l
  rw [ps,timesS]
  exact (z (ll (.inr (next _)) l)).chain (dot_step c v u h p w (Energy.extend t (leP _ _)) l)

theorem projected_approx (c : Coins m) (v : Brackets g) (u : Coherent g) (h : N M)
    (w : Measured T) (t : Energy.Window d T) (l : d ≤ n) (e : n ≤ c.width)
    (z : ∀ x, T x ≤ stretch (pow p) a) (y : plus n (plus k a) ≤ p) :
    Approx (dot c (approx g h d p) T) (dot c (approx g h n p) T) k (unit m p) := by
  apply Within.more ((project c v u h p w t l e).scale k)
  rw [← mul_stretch]
  have x := Energy.mass_mono c w (constM (stretch (pow p) a)) z
  rw [mass_const] at x
  apply ll (left_mono _ x)
  rw [mul_stretch (pow p) m a,stretch_mul,← mul_stretch,← stretch_assoc,unit]
  apply mul_le
  obtain ⟨r,rfl⟩ := apart y
  apply ll (stretch_mono _ (.inr (Cubical.depth_large _)))
  rw [pow,pow,stretch_assoc 1 _ r,stretch_assoc 1 n]
  exact Radius.grows _ _

end FirstJump.Majorants.Internal.L2
