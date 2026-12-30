import FirstJump.Majorants.Fubini
/-! Pointwise trim can equally be supplied as an outer bound for the whole
open event. The proof also produces the bound on the event's open sections. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Majorants.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal Computes Consumer Chart Listing.Lottery Listing.Lottery.Shift
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {X Y : Γ → Real M}
variable {m n x y z w a c h d l r s t p q : N M} {E b U Z α β : Real M} {f g : Fn M}

variable {lev : Fn M}

def OpenTrim (E : Real M) (lev : Fn M) :=
  ∀ b g, Brackets g → Rounding.Cube g → ∀ h (m s : Real M),
    Thin (fun u => Event E b (Chart.record g) h (join m u) s) (lev h)

theorem trim_iff (E : Real M) (lev : Fn M) : Trim E lev ↔ OpenTrim E lev := by
  have c (b Z : Real M) (h : N M) (m s : Real M) :
      ChoiceDef M (fun n u => Fiber E b Z h n (join m u) s) :=
    fun n u => trialD _ (RV.const _) (RV.const _) (Num.const _) n
      (((RV.const _).join u).join (RV.const _))
  have l (b Z : Real M) (h : N M) (m s : Real M) (n : N M) :
      Local n (fun u => Fiber E b Z h n (join m u) s) := by
    intro x y t
    have r := join_local (x:=m) (y:=m) (fun _ _ => rfl) t
    have w := join_local (s:=s) (t:=s) r (fun _ _ => rfl)
    exact trialL _ _ _ _ _ _ _ (w.mono (ll (leP _ _) (leP _ _)))
  constructor
  · intro u b g v z h m s
    let P := fun n t => Fiber E b (Chart.record g) h n (join m t) s
    have d : ChoiceDef M P := c _ _ _ _ _
    have w : nested P := fun r _ => trial_mono r (fun _ _ p => p) _
    have a (n : N M) : Thin (P n) (lev h) :=
      Reading.clopen_thin (fun x => d (Num.const _) x) (l _ _ _ _ _ n) (u b g v z h m s n)
    exact (union_price d w (fun n => (l _ _ _ _ _ n).overt) a).sub
      (fun x => (event_iff _ _ _ _ _ _).mp)
  intro u b g v w h m s n
  exact clopen_price (U:=fun x => Fiber E b (Chart.record g) h n (join m x) s)
    (fun x => c _ _ _ _ _ (Num.const n) x) (l _ _ _ _ _ n)
    ((u b g v w h m s).sub (fun x p => (event_iff _ _ _ _ _ _).mpr ⟨_,p⟩))

/-- Unconditional joint mass bound by the original pointwise trim budget. -/
theorem joint_thin (u : Trim E lev) (b : Real M) (v : Brackets g) (w : Rounding.Cube g)
    (h : N M) :
    Thin (fun x => Event E b (Chart.record g) h (pairPart x) (seedPart x)) (lev h) := by
  let P := Trial E b (Chart.record g) h
  have d : ChoiceDef M P := fun n x => trialD _ (RV.const _) (RV.const _) (Num.const _) n x
  have r : nested P := fun l => trial_mono l (fun _ _ t => t)
  have e (n) : Thin (P n) (lev h) := Reading.clopen_thin
    (trialR _ _ _ _ _) (trialL _ _ _ _ _) (budget_of_trim u b g v w h n)
  apply (union_price d r (fun n => (trialL _ _ _ _ n).overt) e).sub
  intro x p
  obtain ⟨n,y⟩ := (event_iff _ _ _ _ _ _).mp p
  rw [Fiber,split_join] at y
  exact ⟨n,y⟩

end FirstJump.Majorants.Internal
