import RR.ModelPrefixMass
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

theorem pair_cond (c : Coins m) (u : Measured F) (v : Window c.width F)
    (i : N M) (x : Real M) :
    plus (cond c F (S i) x) (cond c F (S i) (flip i x)) =
    plus (cond c F i x) (cond c F i x) := by
  have a (n : N M) (z : Real M) : Measured (fun y => F (patch n z y)) :=
    fun y => u (patchD (Num.const _) (RV.const _) y)
  have b : Measured (fun y => F (patch i x (flip i y))) :=
    fun y => a i x (flipD _ y)
  have h := flip_mass c (a i x) (patch_local i x v) i
  unfold cond
  rw [←mass_plus c (a _ _) (a _ _)]
  simp only [pair_patch]
  rw [mass_plus c (a _ _) b,h]

theorem flip_near (i : N M) (x : Real M) : Agree (flip i x) x i :=
  fun _ l => by rw [flip_bit,ite_eq_right (ne_of_lt l)]

theorem act_flip (r : Rays M) (s i : N M) (x : Real M) :
    r.act s (flip (r.f s i) x) = flip i (r.act s x) := by
  apply Real.by_bit
  intro k
  rw [r.rule,flip_bit,flip_bit,r.rule]
  by_cases h : k = i
  · simp only [h,ite_true]
  rw [ite_eq_right h,ite_eq_right (fun e => h (r.inject s e))]

theorem ev_eq {x y : N M} (h : plus x x = plus y y) : x = y := by
  apply anti
  · apply cancel_stretch (n:=1)
    change stretch x (S 0) ≤ stretch y (S 0)
    rw [stretch_s,stretch_s,stretch_zero,stretch_zero]
    exact Or.inl h
  apply cancel_stretch (n:=1)
  change stretch y (S 0) ≤ stretch x (S 0)
  rw [stretch_s,stretch_s,stretch_zero,stretch_zero]
  exact Or.inl h.symm

theorem mean_eq (c : Coins m) (u : Measured F) (v : Window c.width F)
    (t : Measured H) (w : Window c.width H)
    (i : N M) (e : ∀ x, plus (F x) (F (flip i x)) = plus (H x) (H (flip i x))) :
    mass c F = mass c H := by
  have p : Measured (fun x => F (flip i x)) := fun x => u (flipD _ x)
  have q : Measured (fun x => H (flip i x)) := fun x => t (flipD _ x)
  have f := congrArg (mass c) (funext e)
  rw [mass_plus c u p,mass_plus c t q,flip_mass c u v,flip_mass c t w] at f
  exact ev_eq f

theorem dot_eq (c : Coins m) {A B : Real M → N M}
    (u : Measured A) (v : Window c.width A)
    (t : Measured B) (w : Window c.width B)
    (p : Measured H) (q : Window c.width H)
    (i : N M) (h : ∀ x, H (flip i x) = H x)
    (e : ∀ x, plus (A x) (A (flip i x)) = plus (B x) (B (flip i x))) :
    mass c (fun x => times (A x) (H x)) = mass c (fun x => times (B x) (H x)) := by
  apply mean_eq c (F:=fun x => times (A x) (H x)) (H:=fun x => times (B x) (H x))
    (fun x => timesD (u x) (p x)) (fun x y l => by simp only [v x y l,q x y l])
    (fun x => timesD (t x) (p x)) (fun x y l => by simp only [w x y l,q x y l]) i
  intro x
  rw [h,←add_times,←add_times,e]

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
