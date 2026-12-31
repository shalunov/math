import MartinLR.Weighted.Support
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}

open Shift
variable {R E U V₀ : Fn M} {d₀ k₀ : N M}
variable {r t₀ : Γ → N M}

theorem scoreD (u : Inside U) (n k : N M) (t : Num A i) (w : Num A j) :
    Num A (fun z => score U n (pow (i z)) k (j z)) := by
  apply sigmaD (F:=fun z g => entry U n (pow (i z)) g (j z)) (Num.const _)
  let l := Num.norm (V.last A)
  exact timesD ((FnV.fixed u).call l)
    (Num.cond (p:=fun z : Γ × M.obj => top n (pow (i z.1)) (asN M z.2) (j z.1))
      ((levelD (Num.const _) w.up).and ((l.look w.up).le (powD t.up))) (Num.const _) (Num.const _))

theorem dyadicHalfD (u : Inside U) (n k d : N M) (t : Num A i) (w : Num A j) :
    D A (fun z => aboveHalf U n (pow (i z)) k d (j z)) := by
  have s := scoreD u n k t w
  exact (levelD (Num.const _) w).and ((Num.const _).lt (s.add s))

def admits (U : Fn M) (n k d w i : N M) := i ≤ n ∧ candidate U n (pow i) k d w

theorem admitsD (u : Inside U) (n k d w : N M) : LocalPred M (admits U n k d w) := by
  intro Γ A i t
  have b := tallyD (P:=fun z => aboveHalf U n (pow (i z)) k d)
    (dyadicHalfD u n k d t.up (Num.norm (V.last _))) (Num.const (alphabet n))
  exact (t.le (Num.const _)).and ((levelD (Num.const _) (Num.const _)).and
    (((powD t).eq (Num.const _)).or ((b.le (timesD (Num.const _) (powD t))).and
      (dyadicHalfD u n k d t (Num.const _)))))

def cutoff (U : Fn M) (n k d w : N M) := minim (admits U n k d w)
theorem cutoff_spec (u : Inside U) (l : Level n w) (k d : N M) :
    Machine.Smallest (admits U n k d w) (cutoff U n k d w) :=
  min_spec (admitsD u n k d w) ⟨n,refl _,l,.inl rfl⟩

/-- The *least* listed dyadic cutoff B satisfies B ≤ 20 E. The bound
is in numerator units and includes the full alphabet case. -/
theorem cutoff_bound (c : Cell R V₀ U E n k₀ d₀) (l : Level n w)
    (a : six (pow d₀) < eight (sigma k₀ R)) :
    times (pow (cutoff U n k₀ d₀ w)) (pow d₀) ≤ twenty (expected R k₀ w) := by
  have h := cutoff_spec c.approxIn l k₀ d₀
  rcases casesN (cutoff U n k₀ d₀ w) with z | ⟨i,z⟩
  · rw [z,power_left,stretch_zero]
    have v := mass_lower c.realIn l c.valid
    have y : eight (sigma k₀ R) ≤ eight (expected R k₀ w) :=
      sum_mono (sum_mono (sum_mono v v) (sum_mono v v)) (sum_mono (sum_mono v v) (sum_mono v v))
    exact ll (six_le _) (ll (le_of_lt a) (ll y (ll (leP _ _) (leP _ _))))
  have p : i < cutoff U n k₀ d₀ w := z ▸ next _
  have v := le_of_lt (tll p h.1.1)
  have y := (total (ten (expected R k₀ w)) (times (pow i) (pow d₀))).resolve_left
    (fun b => h.2 _ p ⟨v,c.reads l a b⟩)
  rw [z,pow_next,add_times]
  exact sum_mono (le_of_lt y) (le_of_lt y)

end MartinLR.Weighted
