import RR.ModelStripePrice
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

local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩
local instance : Std.Associative (@times M) := ⟨fun a b c => (Grid.chain a b c).symm⟩
local instance : Std.Commutative (@times M) := ⟨times_comm⟩
variable {U W₁ : Real M → N M}

open Reading Path
variable {B V₀ a₀ : Real M} {b d h C w l : N M} {I K : Γ → N M} {X Z : Γ → Real M}

open Trial
variable {α β γ δ ε ι : Fn M} {p q R : Op M} {g : Real M → Real M}

variable {J : Bi M} {G : Real M → Prop} {t v : N M}

variable {E A₀ : Real M} {o : N M}

theorem stripe_overlap (s : Separates J v i E A₀) (j : N M)
    (y : Thin (OpenAt E 0) n) :
    times (pow n) (plus (size (stripe E A₀ 1 j) (ev j)) (size (stripe E A₀ 0 j) (ev j))) ≤
    times (S (pow n)) (pow (ev j)) := by
  let T := stripe E A₀ 1 j
  let U := stripe E A₀ 0 j
  let V₀ := fun x => ¬T x
  let Y := fun x => T x ∧ U x
  have t : Region M T := stripeR _ _ _ _
  have u : Region M U := stripeR _ _ _ _
  have z : Region M V₀ := fun x => (t x).neg
  have a : Region M Y := fun x => (t x).and (u x)
  have b : Local (ev j) Y := fun x y h p =>
    ⟨stripeL _ _ _ _ x y h p.1,stripeL _ _ _ _ x y h p.2⟩
  have p : Thin Y n := by
    apply y.sub
    intro x h
    apply Classical.byContradiction
    intro k
    have tr (o) (l : stripe E A₀ o j x) : OpenAt A₀ o x :=
      stage_open _ (l.resolve_left (fun g => k (stage_open _ g)))
    exact (s x k).2.mpr (tr _ h.1) ((s x k).1.mpr (tr _ h.2))
  have e : size U (ev j) ≤ plus (size V₀ (ev j)) (size Y (ev j)) := by
    apply union_count (size_card u _) (size_card z _) (size_card a _)
      (slice_local z _) (slice_local a _)
    rintro _ ⟨x,rfl,g⟩
    by_cases l : T x
    · exact .inr ⟨x,rfl,l,g⟩
    exact .inl ⟨x,rfl,l⟩
  have f : plus (size T (ev j)) (size V₀ (ev j)) = pow (ev j) :=
    pieces t (stripeL _ _ _ _)
  apply ll (left_mono _ (monoR (size T (ev j)) e))
  rw [←add_assoc,f,times_add,timesS]
  exact monoR _ (by rw [power_left];exact clopen_price a b p)

theorem stripe_larger (E A₀ : Real M) (o j w : N M) :
    times (pow (ev w)) (size (stripe E A₀ o j) (ev j)) ≤
      size (stripe E A₀ o (plus j w)) (ev (plus j w)) := by
  have h : plus (ev j) (ev w) = ev (plus j w) := by unfold ev;ac_rfl
  rw [power_left,←size_scale (stripeR _ _ _ _) (stripeL _ _ _ _),h]
  exact size_mono (stripeR _ _ _ _) (stripeR _ _ _ _) _ (fun _ a => stripe_up (leP _ _) a)

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
