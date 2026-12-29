import RR.ModelGridCode
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {τ : N M}
variable {o : Op M} {e : N M} {baseTape : Real M}

open Representation Joint
variable {B R T U X Y : Real M} {p₁ q₁ : Op M}

variable {α β γ δ ε ζ η : Fn M}

theorem valid_answer (p : Valid B τ m k₀ d n h w l)
    (q : Inside α) (c : Inside f) (e : Inside g)
    (r : Lists (Level x) (pow x) f) (s : Lists (Outside x y) (pow (plus x y)) g)
    (i : d ≤ x) (u : n ≤ y) (v : h ≤ z)
    (b : stretch (score (clipped w h) h (pow (plus d n)) α) (precision m) <
      volume h (pow (plus d n))) :
    ∃ a, Answer (table B f g τ y z m) (sectionAt a) (plus x y) z (mesh m) k₀ ∧
      stretch (score (sectionAt a) z (pow (plus x y)) α) (precision m) <
        volume z (pow (plus x y)) := by
  obtain ⟨a,rfl⟩ := apart i
  obtain ⟨b₀,rfl⟩ := apart u
  obtain ⟨t,rfl⟩ := apart v
  let π := project (look l) (plane f g) d n
  have j := project_uniform (look_in _) (plane_in c e) p.2.2.1 (plane_lists r s)
  let C := liftRows (clipped w h) π h t
  have y : SeqDef M C := liftD (clippedD _ _) j.1 _ _
  let k := plus (plus d a) (plus n b₀)
  obtain ⟨z,z₁,z₂,z₃⟩ := coded_rows y (h:=plus h t) (fun _ _ r => r.1) (pow k)
  have g₀ : plus (plus d a) (plus n b₀) = plus (plus d n) (plus a b₀) := add_swap _ _ _ _
  have j₀ := j
  rw [g₀] at j₀
  refine ⟨z,⟨sectionD _,fun i z t₀ => ?_,?_⟩,?_⟩
  · obtain ⟨h₀,d₀,u₀⟩ := (z₁ _ _).mp t₀
    exact lift_sub p s u v f _ _ h₀ d₀ u₀
  · change stretch _ (plus k _) ≤ stretch (gridSize _ (pow k)) _
    rw [z₂]
    unfold k
    rw [g₀]
    exact lift_mass (clippedD _ _) (fun _ _ r => r.1) j₀ t p.2.2.2.1
  change stretch (score _ _ (pow k) _) _ < _
  rw [z₃ _ q]
  unfold k
  rw [g₀]
  exact lift_price (clippedD _ _) (fun _ _ r => r.1) j₀ q t b

theorem fire_answer (p : Program o) (q : Inside α) (c : Inside f) (e : Inside g)
    (r : Lists (Level x) (pow x) f) (s : Lists (Outside x y) (pow (plus x y)) g)
    (a : h ≤ x) (b : h ≤ y) (d : h ≤ z) (t : Fires o B (cp τ (cp m k₀)) h)
    (v : stretch (cost α i₀ (lo h)) (precision m) < pow (scale (lo h))) :
    ∃ w, Answer (table B f g τ y z m) (sectionAt w) (plus x y) z (mesh m) k₀ ∧
      stretch (score (sectionAt w) z (pow (plus x y)) (mask_value α i₀ 0)) (precision m) <
        volume z (pow (plus x y)) := by
  obtain ⟨d₀,n,h₀,w,l,j,k,u,y₀,b₀⟩ := p.2 _ _ _ _ _ t
  rw [y₀,stamp_scale] at v
  simp only [cost,stamp,height,width,lo_cp,hi_cp] at v
  exact valid_answer b₀ (mask_value_in q _ _) c e r s (ll j a) (ll k b) (ll u d) v

end RR.Internal.Cubical
