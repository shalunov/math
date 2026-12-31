import MartinLR.Transfer.RegisterFree
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy

namespace Register
variable {K : Real M} {U W : N M → Prop} {i j r k l m n h y : N M} {f b g o : Fn M}

open CDF.Kernel
variable {T T' Y R X Z : Real M} {I J : Γ → N M} {X' Y' : Γ → Real M}

variable {E : Real M → Prop} {P : N M → Prop}

theorem observed (c : Coins k) (u : Region M E) (l : Local c.width E) :
    tally (fun j => E (Energy.point c j)) k = size E c.width := by
  rw [←ind_mass c u l,Energy.mass]
  exact (tally_eq _ _).symm

theorem small_event (c : Coins k) (u : Region M E) (l : Local c.width E)
    (b : pow h*tally (fun j => E (Energy.point c j)) k ≤ k) : Thin E h := by
  apply RR.Internal.Reading.clopen_thin u l
  have e : k = pow c.width := (c.full.card (Lottery.look_in _)).eq (level_count _)
  rw [SignStream.scale,←observed c u l,←e]
  exact ll (.inl (by grind)) b

theorem transfer (v : Full K) (d : LocalPred M U) (n m : N M)
    (p : LocalPred M P) (e : Thin (fun Y => P (encode K U n m Y)) h) :
    pow h*tally P (Mesh.count m (tally U n)) ≤ Mesh.count m (tally U n) := by
  let E := fun Y => P (encode K U n m Y)
  let b := Mesh.count m (tally U n)
  obtain ⟨c,x⟩ := coins_at (cp n m)
  have u : Region M E := fun y => p (encodeD K d n m y)
  have w : Local c.width E := by
    intro R T a f
    unfold E at *
    rwa [←view_local v d (.inl x.symm) a]
  have z := clopen_price u w e
  rw [SignStream.scale,←observed c u w,x] at z
  have t : LocalPred M (fun _ => True) :=
    fun j => (j.eq j).congr (fun _ => iff_of_true rfl trivial)
  have f : Mesh.Trial.Free (fun _ => True) _ b (read K U n m c) (write K U n m c) :=
    free v d (.inl x.symm) (fun _ _ _ _ _ => trivial)
  have q : LocalPred M (fun j => E (Energy.point c j)) := fun j => u (pointD c j)
  have a := Mesh.Trial.inject_count (P:=fun _ => True) (Q:=fun j => E (Energy.point c j))
    (n:=b) t q p f (graph_exists (Num.norm (V.root M))) (fun _ g _ => g)
    (fun _ _ _ _ _ _ r => r) (fun i y s l g _ => by
      change P (read K U n m c (write K U n m c i y))
      rwa [f.written _ _ s l trivial])
  have eq : tally (fun _ => True) (pow (cp n m)) = pow (cp n m) :=
    anti ((tally_card (P:=fun _ => True) t _).subset (initial _) (fun _ g => g.2))
      ((initial _).subset (tally_card (P:=fun _ => True) t _) (fun _ g => ⟨trivial,g⟩))
  simp only [eq,true_and] at a
  have r := ll (mul_rle a (pow h)) (ll (.inl (show b*tally (fun j => E (Energy.point c j))
      (pow (cp n m))*pow h=b*(tally (fun j => E (Energy.point c j)) (pow (cp n m))*pow h)
      by grind)) (mul_lle b z))
  apply dropL (pow_pos (cp n m))
  change _ * (_ * tally P b) ≤ _ * b
  exact ll (.inl (by grind)) (ll r (.inl (by grind)))

theorem sixteen (M : Model.{u}) : pow (4:N M) = 16 := by
  rw [show (4:N M)=S (S (S 1)) from rfl,twoS,twoS,twoS]
  have p : pow (1:N M)=2 := Rates.two
  rw [p]
  grind

end Register
end MartinLR.Transfer

