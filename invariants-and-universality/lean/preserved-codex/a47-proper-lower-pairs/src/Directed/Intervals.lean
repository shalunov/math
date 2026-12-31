import Directed.Division
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

variable {h₀ p₀ a₀ b₀ c₀ : N M}

/-- Binary interval with both endpoints strictly between the endpoints
of the digit interval numbered a. -/
def Within (n m a u : N M) :=
  stretch a m < times u n ∧ times (S u) n < stretch (S a) m

def ticket (n m a i : N M) := plus (after (stretch a m) n) i

theorem ticketD (n m : N M) (a : Num A p) (i : Num A q) :
    Num A (fun z => ticket n m (p z) (q z)) :=
  (afterD (stretchD a (Num.const m)) (Num.const n)).add i

theorem stretch_succ (a m : N M) : stretch (S a) m = plus (stretch a m) (pow m) := by
  rw [←plus_one,stretch_add];rfl

theorem ticket_fits (v : 0 < n) (b : times (S (S w)) n ≤ pow m) (a : N M) (h : i < w) :
    Within n m a (ticket n m a i) := by
  let x := stretch a m
  let z := after x n
  obtain ⟨r,t⟩ := after_spec x v
  constructor
  · exact tll r (Grid.scaled_mono (leP z _) _)
  have c := sum_mono t (Grid.scaled_mono (Sle.mpr h) n)
  have e : plus n (times w n) < pow m := by
    rw [timesS,timesS] at b
    have p := strictR (plus (times w n) n) v
    rw [p0] at p
    rw [comm]
    exact tll p b
  rw [ticket,←ps,add_times,stretch_succ]
  rw [add_assoc] at c
  exact llt c (strictR _ e)

theorem Within.bound (h : Within n m a₀ i) (l : a₀ < n) : i < pow m := by
  apply (split_lt _ _).resolve_right
  intro v
  have r := Grid.scaled_mono (ll v (.inr (next i))) n
  rw [power_left] at r
  exact nlt (ll (stretch_mono _ (Sle.mpr l)) r) h.2

theorem Within.unique (h : Within n m a₀ i) (l : Within n m b₀ i) : a₀ = b₀ := by
  have t := Grid.scaled_mono (.inr (next i)) n
  apply anti
  · apply (total _ _).resolve_right
    intro e
    exact nlt (ll (stretch_mono _ (Sle.mpr e)) (ll (.inr h.1) t)) l.2
  apply (total _ _).resolve_right
  intro e
  exact nlt (ll (stretch_mono _ (Sle.mpr e)) (ll (.inr l.1) t)) h.2

def binaryWord (m i : N M) := pick 0 (fun w => Level m w ∧ Cubical.number m w = i)

theorem binaryWordD (m : N M) (u : Num A p) : Num A (fun a => binaryWord m (p a)) := by
  let w := Num.norm (V.last A)
  exact Num.pick (r:=fun z w => Level m w ∧ Cubical.number m w = p z)
    ((levelD (Num.const _) w).and (((FnV.fixed (Cubical.number_in m)).call w).eq u.up))

theorem binary_spec (l : i < pow m) :
    Level m (binaryWord m i) ∧ Cubical.number m (binaryWord m i) = i := by
  obtain ⟨w,h,t⟩ := Cubical.number_onto l
  have e : binaryWord m i = w := pick_spec (p:=fun w => Level m w ∧ Cubical.number m w = i)
    ⟨h,t⟩ (fun y u => Cubical.number_inj _ _ u.1 h (u.2.trans t.symm))
  rw [e];exact ⟨h,t⟩

end Product

end Directed
