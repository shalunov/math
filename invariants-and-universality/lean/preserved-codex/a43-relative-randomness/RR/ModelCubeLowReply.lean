import RR.ModelCubeGuard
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
variable {o : Op M} {e : N M} {baseTape : Real M}

theorem strict_cancel (u : stretch x n < stretch y n) : x < y :=
  (split_lt _ _).resolve_right (fun b => nlt (stretch_mono _ b) u)

theorem strict_upper (v : Brackets g)
    (u : BoundAt (record g) (coordinate a) 0 (S 1) (S t)) :
    ∃ p, stretch (hi (g (cp a p))) t < pow p := by
  obtain ⟨p,h⟩ := (Rounding.gt_iff v _ _ _).mp u
  refine ⟨p,?_⟩
  have s : stretch (S 1) p = stretch (pow p) 1 := by
    rw [as_succ,stretch_add,show (1:N M) = S 0 from rfl,stretch_s (pow p),stretch_zero]
    rfl
  rw [s,as_succ t,stretch_assoc] at h
  exact strict_cancel h

theorem low_value (u : Enclosed g a p x n)
    (b : stretch (hi (g (cp a p))) t < pow p) : stretch x t < pow n := by
  apply strict_cancel (n:=p)
  rw [stretch_swap,scaled_pow]
  refine tll (llt (stretch_mono _ u.2) ?_) (refl _)
  rw [stretch_swap]
  exact stretch_lt _ b

theorem low_bid (b : stretch (value (lawMap baseTape o) n z (slot e w)) t < pow (depth n)) :
    ∃ i, i < places n ∧ stretch (bid n (payload o n (look z i) e) w) t < pow n := by
  apply Classical.byContradiction
  intro q
  have u := signal_in o n z e w
  have l := sum_sub (const_in (pow n)) (Radius.shift_inside u t) (n:=places n)
    (fun i r => (total _ _).resolve_right (fun d => q ⟨i,r,d⟩))
  rw [accumulated u] at l
  change times (pow n) (places n) ≤ _ at l
  rw [times_pow,places,scaled_pow] at l
  rw [signal_value,depth,pow,stretch_assoc 1] at b
  exact nlt l b

theorem low_payoff (u : scale y ≤ n) (b : stretch (bid n y w) t < pow n) :
    stretch (payoff y w) t < pow (scale y) := by
  have r := stretch_lt (scale y) b
  rw [stretch_swap,bid_exact u,stretch_swap,scaled_pow n] at r
  exact strict_cancel r

/-- A single bound on firing certificates works for every box and precision.
The payoff is the original coefficient-law score of the section payload. -/
theorem bounded_reply (v : FixedPoint (lawMap baseTape o) g)
    (h : Hits o (record g) e) :
    ∃ r, ∀ w t, BoundAt (record g) (coordinate (slot e w)) 0 (S 1) (S t) →
      ∃ y, y ≤ r ∧ Fires o (record g) e y ∧ stretch (payoff (lo y) w) t < pow (scale (lo y)) := by
  obtain ⟨r,u⟩ := decoded v.1.inside h
  refine ⟨r,fun w t h => ?_⟩
  have m : Inside (fun i : N M => scale (lo i)) :=
    graph_exists (scaleD (Num.norm (V.root _)).lo)
  obtain ⟨d,c⟩ := finite_bound m (S r)
  obtain ⟨p,b⟩ := strict_upper v.1 h
  let l := S (plus (slot e w) p)
  obtain ⟨n,z,k,a,s,j⟩ := v.2.2 (plus l r) d
  have q := j (slot e w) p (tll (ltS.mpr (leP _ _)) (leP _ _))
    (tll (ltS.mpr (leQ _ _)) (leP _ _))
  obtain ⟨i,y,b₀⟩ := low_bid (low_value q b)
  obtain ⟨x,p₀⟩ := reply_correct v.1 (f:=lawMap baseTape o) (n:=n) (z:=z)
    ⟨a,s,j⟩ y u (leQ _ _)
  exact ⟨_,x,p₀,low_payoff (ll (c _ (ltS.mpr x)) k) b₀⟩

end RR.Internal.Cubical
