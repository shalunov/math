import FirstJump.Majorants.Cylinder
/-! Uniform control of all level-d means by a finite positive chart trace. -/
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


theorem scopes (v : Inside g) (h t : N M) : Inside (fun w => scope g (cp h w) t) := by
  let i := (Num.const h).cp (Num.norm (V.root M))
  let u := (FnV.fixed v).call (i.cp (Num.const t))
  apply graph_exists
  simp only [scope,Rounding.coordinate,compareAt,lo_cp,hi_cp,zero_stretch,zp,ite_true,
    ite_eq_right nz]
  exact ((i.cp ((Num.const _).cp (u.lo.pred.cp (Num.const _)))).add
    (i.cp (u.hi.s.cp (Num.const _)))).s

theorem common_trace (v : Brackets g) (h d t : N M) :
    ∃ l, ∀ {f : Fn M}, Brackets f → Reads (Chart.record g) (Chart.record f) l →
      ∀ x, lo (quote g h x d t) ≤ hi (quote f h x d t) ∧
        lo (quote f h x d t) ≤ hi (quote g h x d t) := by
  obtain ⟨l,z⟩ := finite_bound (scopes v.inside h t) (S (lastWord d))
  exact ⟨l,fun w e x => read_scope v (slot h x d) t w
    (smaller e (z _ (ltS.mpr (level_le _ _ ⟨x,rfl⟩))))⟩

theorem digit_close (u : Brackets g) (v : Brackets f) (r : S (S k) ≤ p)
    (j : lo (g (cp i (S (S k)))) ≤ hi (f (cp i (S (S k))))) :
    stretch (lo (g (cp i p))) k ≤ plus (stretch (lo (f (cp i p))) k) (pow p) := by
  let t := S (S k)
  have w := close_above u v j p
  have y := ll (v.coherent i t p) (stretch_mono _ (v.narrow i p))
  rw [Cubical.up_unit] at y
  have z : pow t ≤ pow p := by
    obtain ⟨a,rfl⟩ := apart r
    rw [pow,pow,stretch_assoc]
    exact Radius.grows _ _
  have a := ll w (monoL _ (ll y (monoR _ z)))
  rw [Cubical.slack_tick,add_assoc] at a
  apply cancel_stretch (n:=S (S 0))
  rw [stretch_add,← stretch_assoc,ps,ps,p0,← stretch_assoc,ps,ps,p0]
  apply ll a
  rw [stretch_s (pow p),stretch_s (pow p),stretch_zero]
  exact monoR _ (monoL _ (leP _ _))

theorem simple_dot (c : Coins m) (v : Measured F) (u : Measured H) (w : Measured T)
    (z : ∀ x, T x ≤ stretch (pow p) a)
    (r : ∀ x, Approx (F x) (H x) (plus k a) (pow p)) :
    Approx (dot c F T) (dot c H T) k (unit m p) := by
  have e := within_dot c (scaleM (pow (plus k a)) v) (scaleM (pow (plus k a)) u)
    w (a:=pow p) (fun x => by
      change Within (times _ (F x)) (times _ (H x)) _
      rw [power_left,power_left]
      exact r x)
  rw [dot_scale c _ v w,dot_scale c _ u w,power_left,power_left,stretch_assoc,stretch_assoc] at e
  have x := Energy.mass_mono c w (constM (stretch (pow p) a)) z
  rw [mass_const,mul_stretch] at x
  have y := left_mono (pow p) x
  rw [stretch_mul] at y
  have h := e.more y
  rw [Within,← stretch_add,← stretch_add] at h
  exact ⟨cancel_stretch h.1,cancel_stretch h.2⟩

theorem coarse (v : Brackets g) (h d a k : N M) :
    ∃ l, ∀ {f : Fn M}, Brackets f → Reads (Chart.record g) (Chart.record f) l →
      ∀ p, S (S (plus k a)) ≤ p → ∀ {m : N M} (c : Coins m)
        {T : Real M → N M}, Measured T → (∀ x, T x ≤ stretch (pow p) a) →
        Approx (dot c (approx g h d p) T) (dot c (approx f h d p) T) k (unit m p) := by
  obtain ⟨l,y⟩ := common_trace v h d (S (S (plus k a)))
  exact ⟨l,fun w e _ r _ c _ m z =>
    simple_dot c (approxM v.inside _ _ _) (approxM w.inside _ _ _) m z
      (fun x => ⟨digit_close v w r (y w e x).1,digit_close w v r (y w e x).2⟩)⟩

theorem Approx.weaken (e : Approx x y (S k) a) : Approx x y k a := by
  have t : Approx y y (S k) a := ⟨leP _ _,leP _ _⟩
  exact e.chain t

theorem Approx.three (u : Approx x y (S (S k)) a) (v : Approx y z (S (S k)) a)
    (w : Approx z t (S (S k)) a) : Approx x t k a := (u.chain v).chain w.weaken

theorem clopen_pairing (v : Brackets g) (u : Coherent g) (h d a k : N M) :
    ∃ l, ∀ {f : Fn M}, Brackets f → Coherent f → Reads (Chart.record g) (Chart.record f) l →
      ∀ i j, d ≤ i → d ≤ j → ∃ p₀, ∀ p, p₀ ≤ p → ∀ {m : N M} (c : Coins m)
        {T : Real M → N M}, Measured T → Energy.Window d T →
        i ≤ c.width → j ≤ c.width → (∀ x, T x ≤ stretch (pow p) a) →
        Approx (dot c (approx g h i p) T) (dot c (approx f h j p) T) k (unit m p) := by
  let q := S (S k)
  obtain ⟨l,e⟩ := coarse v h d a q
  refine ⟨l,fun {f} w s b i j r t => ?_⟩
  let z := plus q a
  let y := plus (plus i z) (plus j z)
  refine ⟨plus (S (S z)) y,fun p m₀ _ c _ M W ci cj a₀ => ?_⟩
  have mi := ll (leP (plus i z) (plus j z)) (ll (leQ _ _) m₀)
  have mj := ll (leQ (plus i z) (plus j z)) (ll (leQ _ _) m₀)
  exact Approx.three (Within.sym (projected_approx c v u h M W r ci a₀ mi))
    (e w b _ (ll (leP _ _) m₀) c M a₀) (projected_approx c w s h M W t cj a₀ mj)

end FirstJump.Majorants.Internal.L2
