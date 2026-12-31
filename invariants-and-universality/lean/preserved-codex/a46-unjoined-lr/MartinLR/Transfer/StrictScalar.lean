import MartinLR.Transfer.RowRandom
import MartinLR.Transfer.Counting

/-! Strict separation from dyadic endpoints at an internal random row. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open Counting RR.Internal.Cubical
namespace BitOrder
variable {x y r : Real M} {n m k : N M}

theorem zero_late (u : MartinLof r x) (n : N M) : ∃ i, n ≤ i ∧ bit x i = 0 := by
  apply Classical.byContradiction
  intro no
  apply random_not_le u
  have e : bit x = fun i => if i < n then bit (sample (Cyl x n)) i else 1 := by
    funext i
    split
    · exact agreeCyl (sample_mem (Cyl x n)) _ (by assumption)
    rename_i h
    exact (bit_cases _ _).resolve_left (fun z => no ⟨_,(total _ _).resolve_right h,z⟩)
  change Computes (bit r) (bit x)
  rw [e]
  exact (Check.lt ident (kon n)).choose (samplePC (kon _) ident) (kon _)

theorem split_before (x y : Real M) : x=y ∨ Before x y ∨ Before y x := by
  by_cases h : x=y
  · exact .inl h
  have d : LocalPred M (fun i => bit x i ≠ bit y i) :=
    fun i => ((bitD (RV.const _) i).eq (bitD (RV.const _) i)).neg
  obtain ⟨i,f,g⟩ := Machine.least (P:=fun i => bit x i ≠ bit y i)
    (d (Num.norm (V.root M))) (by
      apply Classical.byContradiction
      intro no
      exact h (Real.by_bit fun i => not_not.mp (fun a => no ⟨i,a⟩)))
  have a : Agree x y i := fun j u => not_not.mp (g j u)
  rcases bit_cases x i with z|z
  · exact .inr (.inl ⟨i,a,z,(bit_cases y i).resolve_left fun t => f (z.trans t.symm)⟩)
  exact .inr (.inr ⟨i,fun j u => (a j u).symm,
    (bit_cases y i).resolve_right fun t => f (z.trans t.symm),z⟩)

theorem rank_edge (u : Before x y) : ∃ n, S (rank x n) = rank y n := by
  obtain ⟨i,g,a,b⟩ := u
  exact ⟨S i,by rw [rank_next,rank_next,appendBit,appendBit,rank_agree g,a,b,
    ite_eq_left rfl,ite_eq_right nz]⟩

theorem left_gap (u : Before x y) (h : MartinLof r x) :
    ∃ n, S (rank x n) < rank y n := by
  obtain ⟨i,v⟩ := rank_edge u
  obtain ⟨j,e,z⟩ := zero_late h i
  have p : rank x j < rank y j :=
    (total _ _).resolve_left fun g => nlt (rank_before e g) (v ▸ next _)
  refine ⟨S j,?_⟩
  rw [rank_next,appendBit,z,ite_eq_left rfl]
  exact tll (evlt p) (rank_interval _ _).1

theorem right_gap (u : Before x y) (h : MartinLof r y) :
    ∃ n, S (rank x n) < rank y n := by
  obtain ⟨i,v⟩ := rank_edge u
  obtain ⟨k,p⟩ := strict_prefix h i
  exact ⟨_,llt (Sle.mpr (rank_grow x (v ▸ next _) k)) p⟩

def Gap (x y : Real M) (n : N M) := rank x n + 4 ≤ rank y n

theorem gap_late (h : ∃ n, S (rank x n) < rank y n) :
    ∃ n, ∀ m, n ≤ m → Gap x y m := by
  obtain ⟨n,v⟩ := h
  refine ⟨S (S n),fun m t => ?_⟩
  obtain ⟨k,rfl⟩ := apart t
  rw [sp,sp]
  have l : S (rank x (plus n k)) < rank y (plus n k) :=
    llt (Sle.mpr (rank_grow x (next _) k))
      (tll (stretch_lt _ v) (rankLower _ _ _))
  have a := Sle.mpr l
  have b := (rank_interval x (plus n k)).2
  have c := (rank_interval x (S (plus n k))).2
  have d := (rank_interval y (plus n k)).1
  have f := (rank_interval y (S (plus n k))).1
  unfold Gap
  have w := zle (1:N M)
  rw [show (4:N M)=1+1+1+1 by grind]
  simp only [ev,plus_eq,succ_add] at a b c d f ⊢
  grind

theorem lower_late (h : MartinLof r x) : ∃ n, ∀ m, n ≤ m → 0 < rank x m := by
  obtain ⟨k,u⟩ := strict_prefix h 0
  rw [rank_zero,zero_stretch,zp] at u
  refine ⟨k,fun m e => ?_⟩
  obtain ⟨i,rfl⟩ := apart e
  have a := stretch_lt i u
  rw [zero_stretch] at a
  exact tll a (rankLower _ _ _)

theorem upper_late (h : MartinLof r x) : ∃ n, ∀ m, n ≤ m → S (rank x m) < pow m := by
  obtain ⟨i,_,u⟩ := zero_late h 0
  have p : S (rank x (S i)) < pow (S i) := by
    rw [rank_next,appendBit,u,ite_eq_left rfl,pow,stretch_s]
    exact evlt (rank_bound _ _)
  refine ⟨S i,fun m e => ?_⟩
  obtain ⟨k,rfl⟩ := apart e
  rw [pow,stretch_assoc]
  exact llt (Sle.mpr (rank_grow x (next _) k)) (stretch_lt _ p)

theorem of_not_before (g : ¬Before x y) : LexLE y x :=
  fun i e a => (bit_cases x i).resolve_left (fun b =>
    g ⟨i,fun _ h => (e _ h).symm,b,a⟩)

end BitOrder
end MartinLR.Transfer
