import RR.ModelDyadicBound
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Energy
variable {F H : Real M → N M} {c : Coins m} {Y : Γ → Real M} {r : Rays M}

variable {E : Real M → Prop} {a d b : N M}

theorem cube_cap (c : Coins (pow m)) (h : c.width = m) (r : Rays M)
    (u : Region M E) (v : Local k E) (w : Thin E (fourthPower M))
    (g : k ≤ c.width) (z : Local c.width (crowd r (pow d) E))
    (p : separation a ≤ d) (j : ∀ s, s < eight (pow d) → r.Reaches s k c.width) :
    stretch (size (crowd r (pow d) E) c.width) a ≤ pow m := by
  let l := pow (plus a (fifthPower M))
  have t : Region M (crowd r (pow d) E) := crowdR _ _ u
  have q := spectral c r (indM u) (indW v) (indM t) (indW z) (eight (pow d)) l
    g (refl _) j
  rw [ind_mass c u (v.upward g),ind_mass c t z,ind_dot c u (v.upward g),ind_dot c t z] at q
  have x := clopen_price u (v.upward g) w
  rw [h] at x
  apply dyadic_bound (P:=size E c.width) (d:=d)
  · rw [h]; exact size_max u _
  · rw [h]; exact size_max t _
  · exact p
  · rw [power_left,h]; exact x
  exact ll (left_mono _ (left_mono _ (crowd_lower c r u (pow d) z))) q

theorem crowd_cap (r : Rays M) (w : fourthPower M ≤ b)
    (p : separation a ≤ d) : CrowdCap r (pow d) b a := by
  intro t y n z
  let E := panel t
  have u : Region M E := panelR t
  have v : Local (lo t) E := panelL t
  obtain ⟨l,h⟩ := r.reaches_all (eight (pow d)) (lo t)
  let j := plus l (plus (lo t) n)
  obtain ⟨c,f⟩ := coins_at j
  have g : l ≤ c.width := by rw [f];exact leP _ _
  have a₁ : lo t ≤ c.width := by rw [f];exact ll (leP _ _) (leQ _ _)
  have a₂ : n ≤ c.width := by rw [f];exact ll (leQ _ _) (leQ _ _)
  have b₁ := cheaper (Reading.clopen_thin u v y) w
  have q := cube_cap c f r u v b₁ a₁ (z.upward a₂) p
    (fun s e => ⟨a₁,fun i x => tll ((h s e).2 i x) g⟩)
  have q₁ := ll q (Or.inl (congrArg pow f.symm))
  exact clopen_price (crowdR _ _ u) z (Reading.clopen_thin (crowdR _ _ u) (z.upward a₂) q₁)

def primaryWidth (b : N M) := separation (S (S b))
def auxiliaryWidth (b d : N M) :=
  separation (plus (S (S (S b))) (S (S (S d))))

theorem clean_bound {E : Real M} (w : fourthPower M ≤ b)
    (p : primaryWidth b ≤ d) (q : auxiliaryWidth b d ≤ e)
    (z : Bound E (S b)) :
    Clean (moves (pow_pos d) (pow_pos e)) (residue (pow d) (pow e) E (S b)) ∧
    (∀ x, residue (pow d) (pow e) E (S b) x → ¬OpenAt E (S b) x) ∧
    Thin (fun x => ¬residue (pow d) (pow e) E (S b) x) b :=
  large_residue (crowd_cap _ w p) (crowd_cap _ w q) z (pow_pos _)

theorem no_first {E : Real M} (w : fourthPower M ≤ b)
    (p : primaryWidth b ≤ d) (q : auxiliaryWidth b d ≤ e) :
    ¬FirstOverflow d (pow e) E b := by
  rintro ⟨i,_,_,y,z⟩
  rcases z with ⟨n,l,t⟩|⟨n,l,t⟩
  · exact ne_of_lt (llt (crowd_cap (west M) w p _ y n l) t) rfl
  exact ne_of_lt (llt (crowd_cap (north M) w q _ y n l) t) rfl

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
