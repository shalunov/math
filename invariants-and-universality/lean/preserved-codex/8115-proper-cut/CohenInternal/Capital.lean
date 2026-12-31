import CohenInternal.Counter
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenInternal
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
variable {X Y Z : Γ → Real M} {I J K₀ H L Q T : Γ → N M} {p : N M}

/-- A weak upper comparison of the joint and first-output lower cuts. -/
def small (e d : N M) (V B G : Real M) (l k j : N M) :=
  ∀ t, ∃ h, stretch (stretch (size (both e d V B G k j t) t) l) h ≤
    stretch (size (trial e V B k h) h) t

theorem small_of_not_share (a : ¬ share e d V B G l k j) :
    small e d V B G l k j := by
  obtain ⟨h,w⟩ : ∃ h, ∀ t, ¬ testBound e d V B G l k j h t := by simpa [share] using a
  intro t
  refine ⟨h,?_⟩
  rw [stretch_swap _ l]
  exact le_of_lt ((total _ _).resolve_left (w t))

def stake (e d : N M) (V B G : Real M) (k j p t : N M) (z : Real M) :=
  trial e V B k t z ∧ (hi p ≠ 0 → trial d V G j t z)

def power (l p : N M) := if hi p = 0 then lo p else plus l (S (lo p))

def cash (e d : N M) (V B G : Real M) (l k j p t : N M) :=
  stretch (size (stake e d V B G k j p t) t) (power l p)

def paidAt (e d : N M) (V B G : Real M) (l k j p h x : N M) :=
  ∃ t, stretch x t ≤ stretch (cash e d V B G l k j p t) h

theorem stakeR (e d : N M) (V B G : Real M) (k j p t : N M) :
    Region M (stake e d V B G k j p t) :=
  fun z => (trialR _ _ _ _ _ z).and (((Num.const _).eq (Num.const _)).neg.imp (trialR _ _ _ _ _ z))

theorem stakeL (e d : N M) (V B G : Real M) (k j p t : N M) :
    Local t (stake e d V B G k j p t) :=
  fun _ _ a r => ⟨trialL _ _ _ _ _ _ _ a r.1,fun b => trialL _ _ _ _ _ _ _ a (r.2 b)⟩

theorem flat (e d : N M) (V B G : Real M) (l k j t : N M) (g : hi p = 0) :
    cash e d V B G l k j p t = stretch (size (trial e V B k t) t) (lo p) := by
  have w : stake e d V B G k j p t = trial e V B k t := by
    funext z
    simp [stake,g]
  simp only [cash,power,g,ite_true,w]

theorem held (e d : N M) (V B G : Real M) (l k j t : N M) (g : hi p ≠ 0) :
    cash e d V B G l k j p t = stretch (stretch (size (both e d V B G k j t) t) l) (S (lo p)) := by
  have w : stake e d V B G k j p t = both e d V B G k j t := by
    funext z
    simp [stake,g,both]
  simp only [cash,power,g,ite_false,w,stretch_assoc]

theorem cash_grow (e d : N M) (V B G : Real M) (l k j p t q : N M) :
    stretch (cash e d V B G l k j p t) q ≤ cash e d V B G l k j p (plus t q) := by
  unfold cash
  rw [stretch_swap,← size_scale (stakeR _ _ _ _ _ _ _ _ _) (stakeL _ _ _ _ _ _ _ _ _)]
  apply stretch_mono
  apply size_mono (stakeR _ _ _ _ _ _ _ _ _) (stakeR _ _ _ _ _ _ _ _ _)
  exact fun z a => ⟨writes.grow a.1 (leP _ _),fun b => writes.grow (a.2 b) (leP _ _)⟩

variable {u v₀ a₀ b₀ : N M}

theorem paidAt.later (g : stretch u t ≤ stretch (cash e d V B G l k j p t) h) (a : t ≤ q) :
    stretch u q ≤ stretch (cash e d V B G l k j p q) h := by
  obtain ⟨i,rfl⟩ := apart a
  rw [stretch_assoc]
  have m := stretch_mono i g
  rw [stretch_swap _ h] at m
  exact ll m (stretch_mono h (cash_grow _ _ _ _ _ _ _ _ _ _ _))

theorem transport (x : stretch u t ≤ stretch a₀ h) (z : stretch a₀ q ≤ stretch b₀ t) :
    stretch u q ≤ stretch b₀ h := by
  apply cancel_stretch (n:=t)
  rw [stretch_swap u,stretch_swap b₀]
  have g := stretch_mono q x
  rw [stretch_swap a₀] at g
  exact ll g (stretch_mono h z)

theorem advance_price (e d : N M) (V B G : Real M) (l k j p t : N M) :
    ∃ q, stretch (cash e d V B G l k j (advance e d V B G l j k p) t) q ≤
      stretch (cash e d V B G l k j p q) t := by
  unfold advance
  by_cases g : hi p = 0
  · rw [ite_eq_left g]
    by_cases a : share e d V B G (S l) k j
    · rw [ite_eq_left a];exact ⟨t,refl _⟩
    obtain ⟨q,f⟩ := small_of_not_share a t
    refine ⟨q,?_⟩
    rw [ite_eq_right a,held _ _ _ _ _ _ _ _ _ (by rw [hi_cp];exact nz),lo_cp,
      flat _ _ _ _ _ _ _ _ _ g,stretch_swap _ _ t,stretch_swap _ _ q]
    rw [stretch_s] at f
    rw [stretch_s]
    rw [stretch_add] at f
    rw [← stretch_add]
    exact stretch_mono _ f
  rw [ite_eq_right g]
  by_cases a : share e d V B G l k j
  · obtain ⟨q,f⟩ := a t
    refine ⟨q,?_⟩
    rw [ite_eq_left a,flat _ _ _ _ _ _ _ _ _ (hi_cp _ _),lo_cp,
      held _ _ _ _ _ _ _ _ _ g,stretch_swap _ _ q,stretch_swap _ _ t,stretch_swap _ l t]
    exact stretch_mono _ f
  rw [ite_eq_right a];exact ⟨t,refl _⟩

theorem paidAt.back (x : paidAt e d V B G l k j (advance e d V B G l j k p) h u) :
    paidAt e d V B G l k j p h u := by
  obtain ⟨t,a⟩ := x
  obtain ⟨q,b⟩ := advance_price e d V B G l k j p t
  exact ⟨q,transport a b⟩

end CohenInternal
