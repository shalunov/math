import ADResidues

/-! At least a third of the cell clock survives elimination of the
two spacer margins at overlap of roughly one half. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel TraceGauge Decoration
open scoped Classical

variable {N l : ℕ} {K : ℤ}

def coreTicks (N l : ℕ) (K : ℤ) :=
  (overlap (N*l) K).filter fun i => centralCopy (N:=N) (l:=l) i ∧
    centralCopy (N:=N) (l:=l) (reflectTick K i)

theorem core_size (hN : 0 < N) (hl : 96 ≤ l)
    (h₁ : ((N*l:ℕ):ℤ) ≤ 2*K+12) (h₂ : 2*K ≤ 3*((N*l:ℕ):ℤ)+10) :
    N*l ≤ 3*(coreTicks N l K).card := by
  let D := overlap (N*l) K
  let W := D.filter fun i => centralCopy i ∧ centralCopy (reflectTick K i)
  let F := D.filter fun i => ¬centralCopy i
  let G := D.filter fun i => ¬centralCopy (reflectTick K i)
  let edge := Finset.univ.filter fun i : Fin (N*l) => ¬centralCopy i
  have hs : D ⊆ W ∪ (F ∪ G) := by
    intro i hi
    simp only [W,F,G,Finset.mem_union,Finset.mem_filter,hi,true_and]
    tauto
  have hf : F.card ≤ N*3 := (Finset.card_le_card
    (show F ⊆ edge from fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)).trans (edge_count N l)
  have hg : G.card ≤ N*3 := by
    refine le_trans ?_ (edge_count N l)
    apply Finset.card_le_card_of_injOn (reflectTick K)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    · intro i hi j hj he
      have ha := tick_sum (K:=K) (i:=i) (Finset.mem_filter.mp hi).1
      have hb := tick_sum (K:=K) (i:=j) (Finset.mem_filter.mp hj).1
      rw [he] at ha
      exact Fin.ext (by omega)
  have he := (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le F G) W.card))
  have ho : N*l ≤ 2*D.card+12 := many_ticks h₁ h₂
  have hv := Nat.mul_le_mul_left N hl
  change N*l ≤ 3*W.card
  omega

def gridTime (u : ℤ) (q M : ℕ) (i : Fin M) := endAt u q i.val

theorem grid_disjoint {M q b c : ℕ} {u : ℤ} (hq : 0 < q) (D : Finset (Fin M))
    (hb : -(b:ℤ) < u) (hc : u+M*(q:ℤ) ≤ c) :
    packedReads D (gridTime u q M) q b c := by
  constructor
  · intro i _
    unfold gridTime endAt
    have hl : 0 ≤ i.val*(q:ℤ) := by positivity
    have hr := mul_le_mul_of_nonneg_right (show (i.val:ℤ)+1 ≤ M by omega)
      (Nat.cast_nonneg (α:=ℤ) q)
    rw [add_mul,one_mul] at hr
    omega
  intro i _ j _ k l hk hl he
  unfold gridTime endAt at he
  apply Fin.ext
  have aux (a b : ℕ) (hab : a < b) : a*(q:ℤ)+q ≤ b*(q:ℤ) := by
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right
      (show (a:ℤ)+1 ≤ b by omega) (Nat.cast_nonneg (α:=ℤ) q)
  rcases lt_trichotomy i.val j.val with h|h|h
  · have := aux _ _ h
    omega
  · exact h
  have := aux _ _ h
  omega

end ToralAbC.Nested.Descent.Shift
