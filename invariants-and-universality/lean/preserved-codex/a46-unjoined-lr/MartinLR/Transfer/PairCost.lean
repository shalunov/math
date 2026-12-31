import MartinLR.Transfer.SpacingBits
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 410000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Allocation
variable {p s b₀ : N M} {I U' V' L' : Γ → N M} {R' : Γ → Real M}

def cap (s : N M) := cp (S (Schedule.steps s)) (2*Schedule.span s)
def key (p s w : N M) := cp (Cubical.rank (sample w) p) (pair p s (sample w))

theorem pair_cap (p s : N M) (T : Real M) : pair p s T < cap s := by
  obtain ⟨_,b,_,d⟩ := pair_bound p s T
  rw [←full_pair (pair p s T)]
  apply cp_lt
  exact tll (strictR _ d) (monoL _ (ll b (le_of_lt (IU823FO.next _))))

theorem key_in (p s : N M) : Inside (key p s) :=
  let t := sampleD (Num.norm (V.root M))
  graph_exists ((rankD t (Num.const _)).cp (pairD (Num.const _) (Num.const _) t))

theorem key_eq (u : Level (p+pairBits s) i) (v : Level (p+pairBits s) j)
    (q : key p s i=key p s j) : i=j := by
  obtain ⟨x,rfl⟩ := u
  obtain ⟨y,rfl⟩ := v
  have r := recover (cp_inj q).1 (cp_inj q).2
  exact ((cyl_eq (agreeCyl (sample_mem _))).trans (cyl_eq r)).trans
    (cyl_eq (agreeCyl (sample_mem _))).symm

theorem price {P : N M → Prop} (d : LocalPred M P) (p s n : N M)
    (u : pow n*tally P (cap s) ≤ Schedule.steps s * Schedule.span s) :
    Thin (fun T => P (pair p s T)) n := by
  have a : Region M (fun T => P (pair p s T)) :=
    fun r => d (pairD (Num.const _) (Num.const _) r)
  have l : Local (p+pairBits s) (fun T => P (pair p s T)) :=
    fun _ _ v => by dsimp only; rw [pair_local v];exact id
  have b : IU821FO.size (fun T => P (pair p s T)) (p+pairBits s) ≤ pow p*tally P (cap s) := by
    apply (size_card a _).le (copies_card (Z:=fun i => P i ∧ i<cap s)
      (fun i => (d i).and (i.lt (Num.const _))) (tally_card d _) _) (key_in p s)
    · rintro _ ⟨x,rfl,h⟩
      exact ⟨_,_,rank_bound _ _,⟨l _ _ (agreeCyl (sample_mem _)) h,pair_cap _ _ _⟩,rfl⟩
    rintro _ _ ⟨x,rfl,_⟩ ⟨y,rfl,_⟩ e
    exact key_eq ⟨x,rfl⟩ ⟨y,rfl⟩ e
  apply Reading.clopen_thin a l
  apply ll (stretch_mono _ b)
  rw [SignStream.scale,Grid.powPlus,pairBits,Grid.powPlus,
    show pow p*tally P (cap s)*pow n=pow p*(pow n*tally P (cap s)) by grind]
  rw [span_pow] at u
  exact mul_lle _ u

theorem step_eq (s : N M) :
    pow (4*s)*pow (4*s)*Schedule.lanes s*Rates.ranks s*Rates.ranks s=Schedule.steps s := by
  have h := Rates.spacing_cost s
  unfold Rates.samples Rates.countTrials Rates.scales at h
  simp only [←Counting.mul_eq,Limit.mul_bridge] at h
  exact h

theorem budget (s i : N M) (h : S (S (S i)) + 4*s ≤4*s+4*s) :
    pow (i+4*s) * (8*Schedule.lanes s*Rates.ranks s*Rates.ranks s) ≤ Schedule.steps s := by
  rw [←step_eq]
  have p : pow (i+4*s)*8 ≤ pow (4*s)*pow (4*s) := by
    rw [←Grid.pow3,←Grid.powPlus,←Grid.powPlus]
    apply Grid.mpow
    rw [show (i+4*s)+3=S (S (S i)) + 4*s by simp only [succ_add];grind]
    exact h
  refine ll (.inl ?_) (mul_rle (mul_rle (mul_rle p _) _) _)
  grind

end Allocation
end Visits
end MartinLR.Transfer
