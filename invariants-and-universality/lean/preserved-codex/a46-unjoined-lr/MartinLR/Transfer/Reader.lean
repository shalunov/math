import MartinLR.Core
import FirstJump.Minima.Internal.Jump
import MartinLR.Transfer.Joined

/-! A single uniform clopen stage name for the specified universal
minimum. Its oracle use at stage s is bounded by s. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open RR.Internal RR.Internal.Cubical
namespace Settling
variable {x y z r m U X O : Real M} {i j s n t w : N M} {a b c f : Fn M}

def reader (X : Real M) (s : N M) := minim (Best (Joint.test X) s)

theorem query (u : Computes (bit O) a) (v : Computes (bit O) b)
    (l : Computes (bit O) c) :
    Check (bit O) (fun i => Best (Joint.test (sample (a i))) (b i) (c i)) := by
  apply (Joint.stage_check u (kon 0) v l).neg.both
  apply checkEvery _ (lastWordPC v).succ
  apply Finite.impliesPC (Joint.stage_check (u.ap ident.left)
    (kon 0) (v.ap ident.left) ident.right).neg
  exact Check.le (rankPC (l.ap ident.left) (v.ap ident.left))
    (rankPC ident.right (v.ap ident.left))

theorem same (a : Agree x y s) : Best (Joint.test x) s = Best (Joint.test y) s := by
  funext w
  apply propext
  unfold Best
  simp only [Joint.same_stage a]

theorem local_read (a : Agree x y s) : reader x s=reader y s :=
  congrArg minim (same a)

theorem attainable (X : Real M) (s) : ∃ w, Best (Joint.test X) s w := by
  have l : (1:N M)<pow 1 := by
    rw [pow,show (1:N M)=S 0 from rfl,stretch_s,stretch_zero,ps,p0]
    exact next _
  obtain ⟨m,u⟩ := survivor l (fun n => (FirstJump.Minima.Internal.universal X).2.1 0 n)
  exact bestExists u s

theorem best (X : Real M) (s) : Best (Joint.test X) s (reader X s) := by
  have b : LocalPred M (Best (Joint.test X) s) := by
    rw [same (agreeCyl (sample_mem (Cyl X s)))]
    exact (query (O:=X) (kon _) (kon _) ident).localPred
  exact (min_spec b (attainable X s)).1

theorem readPC (u : Computes (bit O) a) (v : Computes (bit O) b) :
    Computes (bit O) (fun i => reader (sample (a i)) (b i)) := by
  apply Computes.search (query (u.ap ident.left) (v.ap ident.left) ident.right)
  intro i
  simp only [lo_cp,hi_cp,zero_test,ne_eq]
  exact min_spec ((query (O:=O) (kon _) (kon _) ident).localPred)
    (attainable (sample (a i)) (b i))

theorem selfPC (X : Real M) : Computes (bit X) (reader X) := by
  have k := Computes.tab (r:=fun _ => bit X) (o:=bit X) ident
    ((Computes.self (bitIn X)).ap ident.right)
  exact (readPC k ident).cong (fun i => (local_read (agreeCyl (sample_mem (Cyl X i)))).symm)

theorem approximation (h : Minimum X m) :
    Approx X m (Joint.test X) (reader X) :=
  ⟨selfPC X,h.1,h.2,best X⟩

def rough (X : Real M) (n s : N M) :=
  rank (sample (reader X s)) n

theorem grows (X : Real M) (u : n≤s) (v : s≤t) :
    rough X n s ≤ rough X n t :=
  rank_before u ((best X s).le (r:=sample (reader X t))
    (fun b => (best X t).1 (stage_mono v _ b)))

theorem determined (h : Agree x y s) (n) : rough x n s = rough y n s := by
  rw [rough,rough,local_read h]

end Settling
end MartinLR.Transfer

