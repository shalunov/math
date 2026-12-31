import MartinLR.Transfer.Timing
import RR.ModelPairSplit

/-! Every prefix threshold crossing of the finite-stage minimum is
an actual clopen event of the variable tape. -/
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

variable {k u : N M} {d : Fn M}

theorem join_program (e : TLe x O) (u : Computes (bit O) a) (v : Computes (bit O) b) :
    Computes (bit O) (fun i => bit (join x (sample (a i))) (b i)) := by
  let q := (compDiv (bit O)).ap v
  apply (q.right.ifz (e.ap q.left) (samplePC u q.left)).cong
  intro i
  rcases parity (b i) with ⟨j,p|p⟩
  · simp only [p,div_even,lo_cp,hi_cp,ite_true]
    exact (join_spec _ _ _).1.symm
  simp only [p,div_odd,lo_cp,hi_cp,ite_eq_right nz]
  exact (join_spec _ _ _).2.symm

theorem oraclePC (e : TLe x O) (u : Computes (bit O) a) (v : Computes (bit O) b) :
    Computes (bit O) (fun i => Cyl (join x (sample (a i))) (b i)) :=
  Computes.tab (r:=fun i => bit (join x (sample (a i)))) v
    (join_program e (u.ap ident.left) ident.right)

theorem estimatePC (e : TLe x O) (u : Computes (bit O) a)
    (v : Computes (bit O) b) (w : Computes (bit O) c) :
    Computes (bit O) (fun i => rough (join x (sample (a i))) (b i) (c i)) := by
  apply (rankPC (readPC (oraclePC e u w) w) v).cong
  intro i
  unfold rough
  rw [local_read (agreeCyl (sample_mem (Cyl (join x (sample (a i))) (c i))))]

def Cross (x : Real M) (n i s : N M) (r : Real M) :=
  i<rough (join x r) n s

theorem crossPC (e : TLe x O) (u : Computes (bit O) a)
    (v : Computes (bit O) b) (w : Computes (bit O) c) (h : Computes (bit O) d) :
    Check (bit O) (fun i => Cross x (b i) (d i) (c i) (sample (a i))) :=
  Check.lt h (estimatePC e u v w)

theorem steady (x : Real M) (n i s) : Local s (Cross x n i s) := by
  intro r t b a
  have k := Energy.join_agree (x:=x) (y:=x) (fun _ _ => rfl) b
  unfold Cross at *
  rwa [←determined (k.mono (leP s s))]

theorem crossD {N' I S' : Γ → N M} {R : Γ → Real M}
    (x : Real M) (n : Num A N') (i : Num A I) (s : Num A S') (r : RV A R) :
    D A (fun z => Cross x (N' z) (I z) (S' z) (R z)) := by
  have d := (crossPC (Computes.self (bitIn x)) ident.left ident.right.left
    ident.right.right.left ident.right.right.right).localPred
      ((cylD r s).cp (n.cp (s.cp i)))
  simp only [lo_cp,hi_cp] at d
  apply d.congr
  intro z
  have h := agreeCyl (sample_mem (Cyl (R z) (S' z)))
  exact ⟨steady _ _ _ _ _ _ (fun i l => (h i l).symm),steady _ _ _ _ _ _ h⟩

theorem crossR (x : Real M) (n i s) : Region M (Cross x n i s) :=
  fun r => crossD x (Num.const _) (Num.const _) (Num.const _) r

theorem up (x : Real M) (n i s t) (a : n≤s) (b : s≤t) (r) :
    Cross x n i s r → Cross x n i t r :=
  fun h => tll h (grows _ a b)

def observed (x : Real M) (n i s : N M) := size (Cross x n i s) s

theorem massPC (e : TLe x O) (v : Computes (bit O) b)
    (w : Computes (bit O) c) (h : Computes (bit O) d) :
    Computes (bit O) (fun i => observed x (b i) (d i) (c i)) := by
  apply countLevelPC (T:=fun j => slice (Cross x (b j) (d j) (c j)) (c j)) _ w
    (fun j z k => ((slice_iff (steady _ _ _ _) z).mp k).1)
  exact ((levelPC (w.ap ident.left) ident.right).both
    (crossPC e ident.right (v.ap ident.left) (w.ap ident.left) (h.ap ident.left))).congr
      (fun _ => (slice_iff (steady _ _ _ _) _).symm)

end Settling
end MartinLR.Transfer

