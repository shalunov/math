import RR.ModelMarkBalance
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

def accurateAt (r : Rays M) (b : N M) (R : Op M) (g : Real M → Real M) (J : Bi M)
    (t n : N M) (x : Real M) :=
  ∀ w, Box n b w → Distance (response R g x t n w) (J (Path.act r.act w n x)) t 1

def tapeTime (d n : N M) := S (plus n (times n (S (S (S d)))))

theorem tapeTimePC (d : N M) (u : Computes (Null M) α) :
    Computes (Null M) (fun i => tapeTime d (α i)) :=
  (u.add (mulPC u (kon _))).succ

theorem later (d n : N M) : n < tapeTime d n := ltS.mpr (leP _ _)

def Calibrates (r : Rays M) (b : N M) (R : Op M) (g : Real M → Real M) (J : Bi M)
    (G : Real M → Prop) :=
  ∀ k, ∃ U : Real M, Bound U k ∧ ∀ x, G x → ∀ t, k < t → ∀ w n, labels w n b →
    ¬OpenAt U k (Path.act r.act w n x) →
      Distance (response R g x t n w) (J (Path.act r.act w n x)) t 1

theorem time_loss (p : Calibrates r (eight (pow d)) R g J G) (n : N M) :
    Thin (fun x => G x ∧ ¬accurateAt r (eight (pow d)) R g J (tapeTime d n) n x) n := by
  let D := S (S (S d))
  let k := plus n (times n D)
  obtain ⟨U,t,y⟩ := p k
  have v := walk_price (b:=n) (n:=n) (d:=D) r (openR U k) ⟨U,t,fun _ a => a⟩
  apply v.sub
  rintro x ⟨a,e⟩
  apply Classical.byContradiction
  intro h
  apply e
  intro w l
  apply y x a (S k) (next _) w n l.2
  exact fun z => h ⟨w,by rw [eight_pow] at l;exact l.2,z⟩

theorem pos_tape (sol : Solves c p q R) (z : ev (ninth M) ≤ d)
    (l : n < t) (e : EnclosesTrue J v i B) (a : JointCap B (sample v) 0 n C)
    (r : Rays M) (g : Real M → Real M) :
    Thin (fun x => accurateAt r (eight (pow d)) R g J t n x ∧
      ¬ times (pow n) (successes r (eight (pow d)) c R (visible g x) v t n i) ≤
        times (S (S C)) (trials (eight (pow d)) c t n)) (ev n) := by
  apply transfer (h:=depth c t) r z a _ (fun x => markCount r c R (visible g x) v t n i)
    (fun _ _ => mark_in _ _ _ _ _ _ _ _)
  intro x y w u
  apply row_estimate (observeR _ _ _ _ _ _ _ _) (observeL sol _ _ _ _ _ _ _)
    (observe_price g r v i (y w u)).1 l
  intro s p
  obtain ⟨j,h⟩ := e _ _ p
  exact ⟨j,fun _ t => (lt0 _ t).elim,h⟩

theorem neg_tape (sol : Solves c p q R) (z : ev (ninth M) ≤ d)
    (l : n < t) (e : EnclosesFalse J i B) (a : JointCap B (sample v) (lo v) n C)
    (r : Rays M) (g : Real M → Real M) :
    Thin (fun x => accurateAt r (eight (pow d)) R g J t n x ∧
      ¬ times (pow n) (failures r (eight (pow d)) c R (visible g x) v t n i) ≤
        times (S (S C)) (trials (eight (pow d)) c t n)) (ev n) := by
  apply transfer (h:=depth c t) r z a _ (fun x => missCount r c R (visible g x) v t n i)
    (fun _ _ => miss_in _ _ _ _ _ _ _ _)
  intro x y w u
  apply row_estimate (fun z => (observeR _ _ _ _ _ _ _ _ z).neg)
    (observeL sol _ _ _ _ _ _ _).neg (observe_price g r v i (y w u)).2 l
  intro s p
  obtain ⟨j,h⟩ := e (Path.act r.act w n x) s (fun y => p (.inr y))
  exact ⟨j,not_not.mp (fun y => p (.inl y)),h⟩

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
