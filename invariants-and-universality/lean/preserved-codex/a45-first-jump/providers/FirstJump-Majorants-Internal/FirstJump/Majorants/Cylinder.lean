import FirstJump.Majorants.Projection
/-! Exact denominator and a modulus for every conditional mean. -/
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

def cell (x : Real M) (d : N M) (y : Real M) := Agree x y d

theorem cellR (x : Real M) (d : N M) : Region M (cell x d) :=
  fun y => agreeD (RV.const _) y (Num.const _)
theorem cellL (x : Real M) (d : N M) : Local d (cell x d) :=
  fun _ _ e u i h => (u i h).trans (e i h)
theorem cell_mass (c : Coins m) (x : Real M) (r : d ≤ c.width) :
    stretch (Energy.mass c (ind (cell x d))) d = m := by
  have y : size (cell x d) d = 1 := by
    apply Card.value
    apply Card.one (a:=Cyl x d)
    intro w
    exact ⟨fun ⟨_,s,h⟩ => s.trans (cyl_eq h).symm,fun s => ⟨_,s,fun _ _ => rfl⟩⟩
  obtain ⟨t,e⟩ := apart r
  rw [ind_mass c (cellR x d) ((cellL x d).upward r)]
  refine Eq.trans ?_ (card_width c)
  rw [e,size_scale (cellR x d)
    (cellL x d),y,stretch_swap,pow,stretch_assoc]

theorem cell_dot (c : Coins m) (g : Fn M) (h d p : N M) (x : Real M) :
    dot c (approx g h d p) (ind (cell x d)) =
      times (lo (quote g h x d p)) (Energy.mass c (ind (cell x d))) := by
  rw [← const_dot c (indM (cellR _ _)),dot,dot]
  apply congrArg (Energy.mass c)
  funext y
  by_cases w : cell x d y
  · rw [← approxW g h d p x y w]
    rfl
  rw [ind,ite_eq_right w,times_zero,times_zero]

/-- For every level n and every finer counting grid, the conditional clopen
integral is within 2^(-k) of the p-digit prefix mean at the requested node,
once the common precision p is at least n+k. -/
def ConditionalMeans (g : Fn M) :=
  ∀ h (x : Real M) d n k p, d ≤ n → plus n k ≤ p → ∀ {m : N M} (c : Coins m),
    n ≤ c.width →
    let f := ind (cell x d)
    let r := Energy.mass c f
    stretch r d = m ∧ Approx (dot c (approx g h n p) f)
      (times (lo (quote g h x d p)) r) k (times (pow p) r)

theorem conditional_means (v : Brackets g) (u : Coherent g) : ConditionalMeans g := by
  intro h x d n k p l y m c z
  have t := project c v u h p (indM (cellR x d)) (indW (cellL x d)) l z
  rw [cell_dot c g] at t
  refine ⟨cell_mass c x (ll l z),Within.more (t.sym.scale k) ?_⟩
  rw [← mul_stretch]
  apply mul_le
  obtain ⟨b,rfl⟩ := apart y
  apply ll (stretch_mono _ (.inr (Cubical.depth_large _)))
  rw [pow,pow,stretch_assoc 1 _ b,stretch_assoc 1 n]
  exact Radius.grows _ _

end FirstJump.Majorants.Internal.L2
