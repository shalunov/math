import FirstJump.Majorants.Limit
/-! Fair finite dot products and normalized error bounds. All numbers are
internal. A function with precision p denotes its numerator divided by 2^p. -/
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

def Within (x y e : N M) := x ≤ plus y e ∧ y ≤ plus x e
def Approx (x y k cap : N M) := Within (stretch x k) (stretch y k) cap
def unit (m p : N M) := times (pow p) (times (pow p) m)

theorem Within.sym (e : Within x y a) : Within y x a := ⟨e.2,e.1⟩
theorem Within.more (e : Within x y a) (u : a ≤ d) : Within x y d :=
  ⟨ll e.1 (monoR _ u),ll e.2 (monoR _ u)⟩
theorem Within.chain (e : Within x y a) (t : Within y z d) : Within x z (plus a d) := by
  have h := ll e.1 (monoL _ t.1)
  have j := ll t.2 (monoL _ e.2)
  rw [add_assoc,comm d a] at h
  rw [add_assoc] at j
  exact ⟨h,j⟩
theorem Within.scale (e : Within x y a) (k : N M) :
    Within (stretch x k) (stretch y k) (stretch a k) := by
  unfold Within
  rw [← stretch_add,← stretch_add]
  exact ⟨stretch_mono _ e.1,stretch_mono _ e.2⟩

theorem ev_cancel (e : ev x ≤ ev y) : x ≤ y := by
  apply cancel_stretch (n:=1)
  rw [show (1:N M) = S 0 from rfl,stretch_s,stretch_s,stretch_zero,stretch_zero]
  exact e
theorem Approx.chain (v : Approx x y (S k) a) (u : Approx y z (S k) a) :
    Approx x z k a := by
  have w := Within.chain v u
  rw [Within,stretch_s,stretch_s,add_swap,add_swap (stretch x k) (stretch x k)] at w
  exact ⟨ev_cancel w.1,ev_cancel w.2⟩

theorem mul_le (v : x ≤ y) (a : N M) : times x a ≤ times y a := by
  rw [times_comm,times_comm y]
  exact left_mono _ v

theorem mul_stretch (a b k : N M) : times (stretch a k) b = stretch (times a b) k := by
  rw [← power_left,← Grid.chain,power_left]
theorem stretch_mul (a b k : N M) : times a (stretch b k) = stretch (times a b) k := by
  rw [times_comm,mul_stretch,times_comm]

theorem mass_scale (c : Coins m) (a : N M) (v : Measured F) :
    Energy.mass c (Energy.scale a F) = times a (Energy.mass c F) :=
  sigma_times _ (measured_in c v) _

theorem mass_const (c : Coins m) (a : N M) :
    Energy.mass c (constant a) = times a m := times_comm m a

theorem card_width (c : Coins m) : pow c.width = m :=
  (level_count _).value.symm.trans (c.full.card (Cubical.look_in _)).value

theorem dot_le (c : Coins m) (v : Measured F) (u : Measured H) (w : Measured T)
    (r : ∀ x, F x ≤ H x) : dot c F T ≤ dot c H T :=
  Energy.mass_mono c (F:=fun x => times (F x) (T x)) (H:=fun x => times (H x) (T x))
    (fun x => timesD (v x) (w x)) (fun x => timesD (u x) (w x)) (fun x => mul_le (r x) _)

theorem dot_cap (c : Coins m) (v : Measured F) (u : Measured T) (r : ∀ x, F x ≤ a) :
    dot c F T ≤ times a (Energy.mass c T) := by
  rw [← const_dot c u]
  exact dot_le _ v (constM _) u r

theorem within_dot (c : Coins m) (v : Measured F) (u : Measured H) (w : Measured T)
    (e : ∀ x, Within (F x) (H x) a) :
    Within (dot c F T) (dot c H T) (times a (Energy.mass c T)) := by
  unfold Within
  rw [← const_dot c w,← dot_plus c u (constM _) w,← dot_plus c v (constM _) w]
  exact ⟨dot_le c v (plusM u (constM _)) w (fun x => (e x).1),
    dot_le c u (plusM v (constM _)) w (fun x => (e x).2)⟩

theorem norm_cap (c : Coins m) (v : Measured F) (h : ∀ x, F x ≤ pow p) :
    norm c F (constant 0) ≤ unit m p := by
  have e := norm_eq c v (constM 0)
  rw [const_dot c (constM 0),times0,p0] at e
  apply ll (ll (leQ _ _) (.inl e))
  apply ll (dot_cap c v v h)
  apply left_mono
  rw [← mass_const c]
  exact Energy.mass_mono c v (constM _) h

theorem young_dot (c : Coins m) (v : Measured F) (u : Measured H) (w : Measured T)
    (h : ∀ x, T x ≤ pow p) (e : stretch (norm c F H) (ev k) ≤ unit m p) :
    stretch (dot c F T) k ≤ plus (stretch (dot c H T) k) (unit m p) := by
  have y := young c v u w (constM 0) (pow k)
  rw [Credit,dot_comm c H (constant 0),dot_comm c F (constant 0),const_dot c u,
    const_dot c v,times0,times0,p0,zp,pow_mul,power_left,add_times,add_times,power_left,
    power_left] at y
  apply ev_cancel
  rw [ev,ev,add_swap]
  exact ll y (monoR _ (sum_mono e (norm_cap c w h)))

theorem norm_swap (c : Coins m) (F H : Real M → N M) : norm c F H = norm c H F := by
  rw [norm,norm,comm,comm (dot c F H)]

theorem test_transfer (c : Coins m) (v : Measured F) (u : Measured H) (w : Measured T)
    (h : ∀ x, T x ≤ pow p) (e : stretch (norm c F H) (ev k) ≤ unit m p) :
    Approx (dot c T F) (dot c T H) k (unit m p) := by
  rw [dot_comm c T,dot_comm c T]
  exact ⟨young_dot c v u w h e,young_dot c u v w h (by rwa [norm_swap])⟩

end FirstJump.Majorants.Internal.L2
