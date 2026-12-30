import FirstJump.Majorants.Pairing
/-! L² Cauchy estimates from the almost-everywhere martingale limit. -/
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


def approx (g : Fn M) (h n p : N M) (x : Real M) := lo (quote g h x n p)
theorem approxS (v : Inside g) (h p : N M) : Scalar (fun n => approx g h n p) :=
  fun n x => (quoteD (FnV.fixed v) (Num.const _) x n (Num.const _)).lo
theorem approxM (v : Inside g) (h n p : N M) : Measured (approx g h n p) :=
  fun x => approxS v h p (Num.const n) x
theorem approxW (g : Fn M) (h n p : N M) : Window n (approx g h n p) := by
  intro x y t
  rw [approx,approx,quote,quote,slot,slot,cyl_eq t]
theorem approx_cap (v : Rounding.Cube g) (h n p : N M) (x : Real M) :
    approx g h n p x ≤ pow p := v _ _

def Band (g : Fn M) (h q n : N M) (x : Real M) :=
  ∀ m, n ≤ m → lo (quote g h x m q) ≤ hi (limit g x (cp h q)) ∧
    lo (limit g x (cp h q)) ≤ hi (quote g h x m q)

theorem band_thin (ad : AD M) (v : Brackets g) (u : Coherent g) (b : Rounding.Cube g)
    (h q k : N M) : ∃ n, Thin (fun x => ¬Band g h q n x) k := by
  obtain ⟨B,s,a⟩ := small_exception ad v u b
  let P := fun n x => OpenAt B (S k) x ∨ Band g h q n x
  have d : ChoiceDef M P := by
    intro Γ A i X t x
    apply D.or (openD (RV.const _) (Num.const _) x)
    apply D.allN
    let m := Num.norm (V.last A)
    let y := quoteD (FnV.fixed v.inside) (Num.const h) x.up m (Num.const q)
    let w := (limitD (FnV.fixed v.inside) x.up).call (Num.const (cp h q))
    exact (t.up.le m).imp ((y.lo.le w.hi).and (w.lo.le y.hi))
  have l : nested P := fun r _ p => p.imp id (fun y m t => y m (ll r t))
  have e (x) : ∃ n, P n x := by
    by_cases z : OpenAt B (S k) x
    · exact ⟨0,.inl z⟩
    obtain ⟨n,w⟩ := converges v.inside b (a x (fun d => z (d _))) h q
    exact ⟨n,.inr w⟩
  obtain ⟨n,y⟩ := eventual_all ad d l e (S k)
  have o : Thin (OpenAt B (S k)) (S k) :=
    ⟨B,(bound_iff _ _).mpr ((small_iff _).mp s _),fun _ => id⟩
  exact ⟨n,(o.either y).sub (fun _ t => or_iff_not_imp_left.mpr
    (fun f j => t (j.resolve_left f)))⟩

theorem band_side (v : Brackets g) (b : Rounding.Cube g) (e : Band g h (S (S k)) n α)
    (r : n ≤ i) (t : n ≤ j) (p : N M) (b₀ : S (S k) ≤ p) :
    stretch (approx g h i p α) k ≤ plus (stretch (approx g h j p α) k) (pow p) := by
  let q := S (S k)
  have d := (limit_brackets v b α).narrow h q
  have s := ll (v.narrow (slot h α i) q)
    (monoS (ll (e i r).1 (ll d (monoS (ll (e j t).2 (v.narrow _ _))))))
  have w := ll (v.coherent (slot h α i) p q) (stretch_mono p s)
  have y := v.coherent (slot h α j) q p
  have f : stretch (approx g h i p α) q ≤
      plus (stretch (approx g h j p α) q) (stretch (pow p) (S (S 0))) := by
    rw [Cubical.up_unit,Cubical.up_unit,Cubical.up_unit] at w
    have j₀ := ll y (stretch_mono _ (v.narrow _ _))
    rw [Cubical.up_unit] at j₀
    have e : pow q ≤ pow p := by
      obtain ⟨d,rfl⟩ := apart b₀
      rw [pow,pow,stretch_assoc]
      exact Radius.grows _ _
    rw [stretch_s (pow p),stretch_s (pow p),stretch_zero,← add_assoc,
      ← add_assoc,← add_assoc]
    exact ll w (monoL _ (monoL _ (monoL _ (ll j₀ (monoR _ e)))))
  apply cancel_stretch (n:=S (S 0))
  rw [stretch_add,← stretch_assoc,ps,ps,p0,← stretch_assoc,ps,ps,p0]
  exact f

def budgetError (P : Real M → Prop) (p k : N M) (x : Real M) :=
  plus (pow p) (times (stretch (pow p) k) (ind P x))

theorem errorM (r : Region M P) (p k : N M) : Measured (budgetError P p k) :=
  plusM (constM _) (scaleM _ (indM r))

theorem error_bound (c : Coins m) (r : Region M P) (l : Local c.width P) (u : Thin P k)
    (p : N M) : Energy.mass c (budgetError P p k) ≤ ev (times (pow p) m) := by
  change Energy.mass c (fun x => plus (constant (pow p) x)
    (Energy.scale (stretch (pow p) k) (ind P) x)) ≤ _
  rw [mass_plus c (constM _) (scaleM _ (indM r)),mass_const,mass_scale c _ (indM r),
    ind_mass c r l,mul_stretch,← stretch_mul]
  exact monoR _ (left_mono _ (ll (clopen_price r l u) (.inl (card_width c))))

theorem norm_side (c : Coins m) (u : Measured F) (v : Measured H) (r : Measured T)
    (w : ∀ x, F x ≤ pow p) (s : Energy.mass c T ≤ ev (times (pow p) m))
    (l : ∀ x, stretch (F x) k ≤ plus (stretch (H x) k) (T x)) :
    stretch (dot c F F) k ≤ plus (stretch (dot c H F) k) (ev (unit m p)) := by
  have y := dot_le (H:=fun x => plus (Energy.scale (pow k) H x) (T x)) c (scaleM (pow k) u) (plusM (scaleM (pow k) v) r) u
    (fun x => by change times (pow k) (F x) ≤ plus (times (pow k) (H x)) (T x)
                 rw [power_left,power_left];exact l x)
  rw [dot_plus c (scaleM _ v) r u,dot_scale c _ u u,dot_scale c _ v u,
    power_left,power_left,dot_comm c T F] at y
  apply ll y
  apply monoR
  apply ll (dot_cap c u r w)
  have t := left_mono (pow p) s
  rw [ev,times_add] at t
  exact t

theorem diff_bound (c : Coins m) (u : Measured F) (v : Measured H)
    (r : Region M P) (l : Local c.width P) (e : Thin P (S (S k)))
    (f : ∀ x, F x ≤ pow p) (g : ∀ x, H x ≤ pow p)
    (t : ∀ x, ¬P x → Approx (F x) (H x) (S (S k)) (pow p)) :
    stretch (norm c F H) k ≤ unit m p := by
  let d := S (S k)
  have a (x) : Approx (F x) (H x) d (budgetError P p d x) := by
    by_cases b : P x
    · rw [budgetError,ind,ite_eq_left b,times_one]
      exact ⟨ll (stretch_mono d (f x)) (ll (leQ _ _) (leQ _ _)),
        ll (stretch_mono d (g x)) (ll (leQ _ _) (leQ _ _))⟩
    exact Within.more (t x b) (leP _ _)
  have z := error_bound c r l e p
  have y := sum_mono (norm_side c v u (errorM r _ _) g z (fun x => (a x).2))
    (norm_side c u v (errorM r _ _) f z (fun x => (a x).1))
  rw [add_swap,← stretch_add,← stretch_add,comm (dot c H H),← norm_eq c u v,stretch_add] at y
  have s := drop_add y
  rw [stretch_s,stretch_s] at s
  exact ev_cancel (ev_cancel s)

def LargeDiff (g : Fn M) (h i j p k : N M) (x : Real M) :=
  ¬Approx (approx g h i p x) (approx g h j p x) k (pow p)

theorem strong_cauchy (ad : AD M) (v : Brackets g) (u : Coherent g) (b : Rounding.Cube g)
    (h k : N M) : ∃ n, ∀ i j, n ≤ i → n ≤ j → ∀ p, S (S (S (S k))) ≤ p → ∀ {m : N M} (c : Coins m),
      i ≤ c.width → j ≤ c.width →
      stretch (norm c (approx g h i p) (approx g h j p)) k ≤ unit m p := by
  let d := S (S k)
  obtain ⟨n,t⟩ := band_thin ad v u b h (S (S d)) d
  refine ⟨n,fun i j r s p p₀ {_} c l w => ?_⟩
  let P := LargeDiff g h i j p d
  have a : Measured (approx g h i p) := approxM v.inside h i p
  have z : Measured (approx g h j p) := approxM v.inside h j p
  have R : Region M P := by
    intro Γ A X x
    let y := stretchD (a x) (Num.const d)
    let q := stretchD (z x) (Num.const d)
    exact ((y.le (q.add (Num.const _))).and (q.le (y.add (Num.const _)))).neg
  have L : Local c.width P := by
    intro x y e
    unfold P LargeDiff
    rw [approxW g h i p x y (e.mono l),approxW g h j p x y (e.mono w)]
    exact id
  have e : Thin P d := t.sub (fun x y t => y ⟨band_side v b t r s p p₀,band_side v b t s r p p₀⟩)
  exact diff_bound c a z R L e (approx_cap b _ _ _) (approx_cap b _ _ _)
    (fun _ y => not_not.mp y)

end FirstJump.Majorants.Internal.L2
