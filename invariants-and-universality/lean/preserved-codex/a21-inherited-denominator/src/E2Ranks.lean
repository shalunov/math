import E2Packet

/-! Each rank is allocated before the word is formed. The fine domains
include slots over the enlarged common X, not just the local pattern time. -/
noncomputable section
open Function
namespace ToralAbC.Nested.Budget
open Symbolic Feldman

theorem rank_room {ι : Type} [Fintype ι] (d : ι → ℕ) (i : ι) :
    d i ≤ Fintype.card (Σ j, Fin (d j)) := by
  have e : Fin (d i) ↪ Σ j, Fin (d j) := Embedding.sigmaMk (β := fun j => Fin (d j)) i
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective

def allocate {ι : Type} [Fintype ι] (d : ι → ℕ) {cap : ℕ}
    (h : Fintype.card (Σ j, Fin (d j)) ≤ cap) : (Σ j, Fin (d j)) ↪ Fin cap :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb h)

def packRanks {ι : Type} (src dst : ι → ℕ) (k : ℕ) (h : ∀ i, src i*k ≤ dst i) :
    (Σ i, Fin (src i) × Fin k) ↪ Σ i, Fin (dst i) :=
  Embedding.sigmaMap (Embedding.refl ι) (fun i =>
    finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (h i)))

namespace Packet
variable {ι : Type} [Fintype ι] (F : Packet ι)

theorem coarse_room : Fintype.card F.Coarse ≤ F.M :=
  le_trans (Nat.le_succ _) (Nat.le_add_right _ _)
theorem fine_room : Fintype.card F.Fine ≤ F.N := Nat.le_succ _

def coarseSlots : F.Coarse ↪ Fin F.M := allocate _ F.coarse_room
def fineSlots : F.Fine ↪ Fin F.N := allocate _ F.fine_room

theorem M_bound (i : ι) : F.coarseSize i ≤ F.M :=
  (rank_room F.coarseSize i).trans F.coarse_room
theorem N_bound (i : ι) : F.fineSize i ≤ F.N :=
  (rank_room F.fineSize i).trans F.fine_room

theorem shape_bound (i : ι) : (F.shape i).M ≤ F.M :=
  le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < (2:ℕ)) F.z))
    ((le_max_left _ _).trans (F.M_bound i))

theorem input_bound (i : ι) : 2*(F.v+(F.need i).extraClasses) ≤ F.v*digits F.M := by
  have h := (le_upper (fun j => 2*(F.v+(F.need j).extraClasses)) i).trans
    (Nat.le_add_left (upper (fun j => 2*(F.v+(F.need j).extraClasses)))
      (Fintype.card F.Coarse + 1))
  have hm : 2*(F.v+(F.need i).extraClasses) ≤ F.M := h
  have hv := F.positive
  exact (hm.trans (show F.M ≤ digits F.M by unfold digits;omega)).trans
    (Nat.le_mul_of_pos_left _ (by omega))

theorem X_bound (i : ι) : (F.shape i).X ≤ F.X := by
  have h := F.shape_bound i
  exact Nat.pow_le_pow_right (pow_pos (by decide : 0 < (2:ℕ)) F.v)
    (show digits (F.shape i).M ≤ digits F.M by unfold digits;omega)

theorem N_shape (i : ι) : (F.shape i).N ≤ F.nextRankSize i F.X :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (F.X_bound i)))))

theorem M_to_coarse (i : ι) : (F.shape i).M * 2^F.z ≤ F.coarseSize i := le_max_left _ _
theorem X_to_fine (i : ι) : F.nextRankSize i F.X * 2^F.z ≤ F.fineSize i :=
  (le_max_left _ _).trans (le_max_right _ _)

def placeCoarse :
    (Σ i, Fin (F.shape i).M × Fin (2^F.z)) ↪ Fin F.M :=
  (packRanks (fun i => (F.shape i).M) F.coarseSize _ F.M_to_coarse).trans F.coarseSlots

def placeFine :
    (Σ i, Fin (F.nextRankSize i F.X) × Fin (2^F.z)) ↪ Fin F.N :=
  (packRanks (fun i => F.nextRankSize i F.X) F.fineSize _ F.X_to_fine).trans F.fineSlots

def placeOriginalFine :
    (Σ i, Fin (F.shape i).N × Fin (2^F.z)) ↪ Fin F.N :=
  (packRanks (fun i => (F.shape i).N) F.fineSize _
    (fun i => (Nat.mul_le_mul_right _ (F.N_shape i)).trans (F.X_to_fine i))).trans F.fineSlots

def PerHistory (i : ι) :=
  let d := F.need i
  d.minWindowsExp ≤ F.u ∧ d.minColumnExp ≤ F.A ∧
  Twist.blocks F.n F.a.q * 2^(2*d.kernel) ∣ F.U₁ ∧
  d.minCoarse ≤ F.M ∧ d.minFine ≤ F.N ∧
  2*(F.v+d.extraClasses) ≤ F.v*digits F.M ∧
  d.K.val*d.P.val*F.U₁*2^(F.v*digits F.M) ≤ F.N ∧
  (F.shape i).X ≤ F.X ∧ (F.shape i).N ≤ F.nextRankSize i F.X ∧
  (F.shape i).J = F.J ∧ 2*(F.shape i).J*prime F.n^2 ∣ F.k

theorem per_history (i : ι) : F.PerHistory i := by
  have hz := F.z_bounds i
  have ha : F.u+1 ≤ F.A := by unfold A;omega
  refine ⟨(le_upper (fun j => (F.need j).minWindowsExp) i).trans (le_max_right _ _),
    by unfold A;omega,F.repeat_div i,(le_max_right _ _).trans (F.M_bound i),
    ((le_max_right _ _).trans (le_max_right _ _)).trans (F.N_bound i),F.input_bound i,
    ?_,F.X_bound i,F.N_shape i,rfl,sizes_divides F.n F.a (F.shape i) rfl rfl ha⟩
  rw [pow_mul, mul_assoc (_ * _) F.U₁]
  change (F.need i).K.val * (F.need i).P.val * F.U₂ ≤ F.N
  exact (le_max_left _ _).trans (F.N_bound i)
end Packet
end ToralAbC.Nested.Budget
