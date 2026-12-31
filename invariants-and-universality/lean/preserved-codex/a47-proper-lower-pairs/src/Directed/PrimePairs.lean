import Directed.PrimeAbove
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

namespace PrimeRow
variable {u₀ p₀ q₀ h₀ : N M}

theorem sequence_injective (p : sequence i = sequence j) : i = j :=
  anti ((total _ _).resolve_right fun t => ne_of_lt (seq_lt t) p.symm)
    ((total _ _).resolve_right fun t => ne_of_lt (seq_lt t) p)

theorem seq_prime (i : N M) : Prime (sequence i) := by
  rcases casesN i with rfl|⟨k,rfl⟩
  · rw [seq0];exact (above_min _).1.2
  rw [seqS]
  exact (above_min _).1.2

theorem seq_gt (i : N M) : six M < sequence i := by
  have h : six M < sequence (0 : N M) := by rw [seq0];exact (above_min _).1.1
  rcases zle i with u|u
  · rwa [←u]
  exact tll h (.inr (seq_lt u))

theorem seq_odd (i : N M) : ∃ k, sequence i = S (ev k) := by
  obtain ⟨k,p|p⟩ := parity (sequence i)
  · have a : S (1 : N M) ≤ six M := Sle.mpr (ss.mpr (ltS.mpr (zle _)))
    have b : Factor (S 1) (sequence i) := by
      refine ⟨next _,k,?_⟩
      rw [times_comm,timesS,times_comm 1,times_one,p]
      rfl
    exact ((seq_prime i).2 _ (llt a (seq_gt i)) b).elim
  exact ⟨k,p⟩

theorem pairs (M : Model.{u}) :
    ∃ f : Fn M, Effective f ∧ Inside f ∧
      (∀ i, Prime (f i) ∧ S (six M) ≤ f i ∧ ∃ k, f i = S (ev k)) ∧
      ∀ i j b c, f (cp i b) = f (cp j c) ↔ i = j ∧ b = c := by
  refine ⟨sequence,sequencePC,sequencePC.inside,fun i =>
    ⟨seq_prime i,Sle.mpr (seq_gt i),seq_odd i⟩,?_⟩
  exact fun i j b c => ⟨fun h => cp_inj (sequence_injective h),by rintro ⟨rfl,rfl⟩;rfl⟩

end PrimeRow

theorem prime_implementation {g : Arithmetic M} (c : Cyclic g PrimeRow.sequence)
    (m : ∀ r, hi r ≤ 1 → Moves g r) :
    ∃ d : Design M, d.prime = PrimeRow.sequence ∧ Implementation g d :=
  construct PrimeRow.sequencePC.inside c m

end Product

end Directed
