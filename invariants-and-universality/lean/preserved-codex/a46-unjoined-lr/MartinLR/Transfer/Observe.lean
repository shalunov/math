import MartinLR.Transfer.ArrayTotal

/-! Observable comparison tests on actual output arrays. At depth n+k
the test sees the indicated prefix of the actual sign's output only. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}
  {I J K L : Γ → N M}

namespace Mesh
variable {b m w a : N M} {F : Γ → Fn M} {W X : Γ → N M}

variable {R O Y Z B : Real M} {E : N M → Prop} {d : N M}

theorem own_digit (n : N M) (Y : Real M) (i : N M) :
    digit (pow n) (pack n Y) i=rank (lane i Y) n := by
  unfold digit
  rw [add_row,←plus_eq,cut_plus]

theorem own_path (n h : N M) (Y : Real M) : Path (pow n) h (pack n Y h) (pack n Y) :=
  ⟨pack_in _ _,fun _ _ => size _ _ _,rfl,fun i _ => by
    rw [own_digit];exact ⟨rank_bound _ _,add_row _ _ _⟩⟩

theorem recognize (p : ∀ k, pack (n+k) Y h=pack (n+k) Z h) : Same h Y Z := by
  intro i l
  apply Real.by_bit
  intro j
  have z := row_match (own_path (n+S j) h Z) (p _) l
  rw [own_digit] at z
  exact rank_eq_agree z.symm j (tll (IU823FO.next j) (leQ n (S j)))

theorem coarser (a : l≤k) (v : pack (n+k) Y h=pack (n+k) Z h) :
    pack (n+l) Y h=pack (n+l) Z h := by
  obtain ⟨m,rfl⟩ := apart a
  rw [plus_eq,show n+(l+m)=n+l+m by grind] at v
  rw [←project (n+l) m Y h,←project (n+l) m Z h,v]

def Witness (side : Prop) (h n d : N M) (E : N M → Prop) (k w : N M) (R Y Z : Real M) :=
  AtMesh h n (up E (count n h) d) R Y k ∧
  AtMesh h n (down E (count n h) d) R Z k ∧
  E (pack n Y h) ∧ ¬E (pack n Z h) ∧
  (if side then pack (n+k) Y h else pack (n+k) Z h)=w

def Seen (side : Prop) (h n d : N M) (E : N M → Prop) (k w : N M) :=
  ∃ R Y Z, Witness side h n d E k w R Y Z

def Found (side : Prop) (h n d : N M) (E : N M → Prop) (B : Real M) :=
  ∃ R Y Z, Comparison h n d E R Y Z ∧ Same h (if side then Y else Z) B

theorem witnessD {U V R : Γ → Real M} (side : Prop) (h n d : N M) (e : LocalPred M E)
    (k : Num A K) (w : Num A W) (r : RV A R) (u : RV A U) (v : RV A V) :
    D A (fun z => Witness side h n d E (K z) (W z) (R z) (U z) (V z)) := by
  let a := packD (Num.const n) u (Num.const h)
  let b := packD (Num.const n) v (Num.const h)
  let a' := packD ((Num.const n).add k) u (Num.const h)
  let b' := packD ((Num.const n).add k) v (Num.const h)
  have q : Num A (fun z => if side then pack (n+K z) (U z) h else pack (n+K z) (V z) h) := by
    by_cases l : side
    · simp only [ite_eq_left l];exact a'
    simp only [ite_eq_right l];exact b'
  exact (meshD h n (Charge.weightD e _ _) r u k).and
    ((meshD h n (Charge.weightD e _ _) r v k).and
      ((e a).and ((e b).neg.and (q.eq w))))

theorem seenD (side : Prop) (h n d : N M) (e : LocalPred M E)
    (k : Num A K) (w : Num A W) : D A (fun z => Seen side h n d E (K z) (W z)) :=
  D.exR (D.exR (D.exR (witnessD side h n d e k.up.up.up w.up.up.up
    (RV.view (V.last A)).up.up (RV.view (V.last A.up)).up (RV.view (V.last A.up.up)))))

theorem price_seen (side : Prop) (e : LocalPred M E) (p : 2≤d)
    (lo : count n h≤4*tally E (count n h)) (hi : 2*tally E (count n h)≤count n h)
    (k : N M) :
    count (n+k) h≤4*d*tally (Seen side h n d E k) (count (n+k) h) := by
  apply fair_exact e (fun i => seenD side h n d e (Num.const k) i) p lo hi k side
  rintro R Y Z ⟨a,b,c,g⟩
  exact ⟨R,Y,Z,a k,b k,c,g,rfl⟩

end Mesh
end Kernel
end CDF
end MartinLR.Transfer
