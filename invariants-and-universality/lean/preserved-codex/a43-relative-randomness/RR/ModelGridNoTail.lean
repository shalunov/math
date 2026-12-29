import RR.ModelGridExclusion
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

variable {V : N M → Real M}

/-- One horizon is chosen after bounding all successful mesh programs.
The fresh column depth may still be increased after this choice. -/
theorem no_grid_tail (v : FixedPoint (lawMap baseTape o) g) (p : Program o)
    (b : Brackets f) (w : ∀ m, Priced (record f) (record g) U m (V m)) (n τ : N M) :
    ¬(∀ t, n ≤ t → ∃ H, ∀ h, H ≤ h →
      BrokenGrid (record g) (trim (reader M) t) f programLength V τ n h) := by
  intro fail
  obtain ⟨r,z⟩ := common_grid v p b n
  let t := plus n r
  obtain ⟨H,k⟩ := fail t (leP _ _)
  let h := plus t H
  let d := plus t (extent (S n) h)
  have a : t ≤ d := leP _ _
  have q : t ≤ S d := ll a (.inr (next _))
  obtain ⟨α,β,u,y,i,j⟩ := grids_exist (S d) t
  obtain ⟨m,m₀,l,s,_,_,e,c,x⟩ := k h (leQ _ _) r d (ll (leP _ _) a) (leQ _ _) α β u y i j
  exact z (S d) t h (leQ _ _) q (leP _ _) α β u y i j τ m s U (V m) m₀ l (w m)
    (uniform_gap b.inside u y c e x)

theorem priced_saving (v : FixedPoint (lawMap baseTape o) g) (u : Brackets f)
    (c : Cube f) (z : Below (record f) R) (high : ¬Below (record f) (record g))
    (low : Below (record g) (record f)) (b : law baseTape U = record g) :
    ∃ (q : Op M) (E T : Real M) (V : N M → Real M), Small E ∧
      (∀ x, ¬AllOpen E x → Single (focus q) R x) ∧ Saving f programLength precision V R T q ∧
      ∀ m, Priced (record f) (record g) U m (V m) := by
  obtain ⟨q,E,T,h,d,a⟩ := rounded_plateaus v u c z high low (programLengthPC M)
  let V := fun m => Classical.choose (priced_exists (record f) (record g) U m)
  have s (m) : Priced (record f) (record g) U m (V m) :=
    Classical.choose_spec (priced_exists _ _ _ _)
  refine ⟨q,E,T,V,h,d,fun m => ?_,s⟩
  obtain ⟨j,t,w⟩ := a m
  refine ⟨j,S 1,S 1,depth_large _,fun e r i => ?_,w⟩
  have s₀ := s m
  have y := t e r
  rw [← b] at s₀ y
  exact guard_price s₀ y i

end RR.Internal.Cubical
