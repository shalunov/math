import IU1853InfiniteFan
import IU1853TeethMap

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation

/-- The infinitely many child cones at s give teeth along the zero spine
above the block for s followed by i. Thin after applying φ, so that each
tooth ends strictly before the next chosen spine node. -/
theorem fan_comb_in_image {T : Set (List ℕ)} (ht : NatTree T) (hw : WellFoundedTree T)
    {A : Set (List ℕ)} (hAT : A ⊆ T) (hA : A.Infinite) (i : Bool)
    {φ : BinNode → BinNode} (hφ : PreservesDirections φ) :
    ∃ t, IsZeroOneComb t ∧ range t ⊆ (φ ∘ teethMap i) '' A := by
  obtain ⟨s,k,a,hk,ha,hfan⟩ := infinite_fan_of_wellFounded ht hw hAT hA
  let base := teethMap i s ++ [i]
  let w (n : ℕ) := base ++ List.replicate (k n) false
  let spine (n : ℕ) := φ (w n)
  let tooth (n : ℕ) := φ (teethMap i (a n))
  have hzero (m n : ℕ) (hmn : m < n) : spine m ++ [false] <+: spine n := by
    apply hφ
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show k m + 1 ≤ k n from hk hmn)
    refine ⟨List.replicate r false,?_⟩
    simp only [w,hr,List.replicate_add,List.replicate_one,List.append_assoc]
  have hone (n : ℕ) : spine n ++ [true] <+: tooth n := by
    apply hφ
    have hp := teethMap_prefix i (hfan n)
    rw [teethMap_child] at hp
    exact hp
  have hlen (n : ℕ) : n ≤ (spine n).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have h := (hzero n (n+1) (Nat.lt_succ_self n)).length_le
      simp only [List.length_append,List.length_cons,List.length_nil] at h
      exact (Nat.succ_le_succ ih).trans h
  let p : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0
    (fun _ j => max (j+1) ((tooth j).length+1))
  have hstep (n : ℕ) : p n < p (n+1) := le_max_left (p n + 1) ((tooth (p n)).length+1)
  have hgap (n : ℕ) : (tooth (p n)).length < p (n+1) :=
    le_max_right (p n + 1) ((tooth (p n)).length+1)
  refine ⟨tooth ∘ p,⟨spine ∘ p,fun n => hzero _ _ (hstep n),?_⟩,?_⟩
  · exact fun n => ⟨hone (p n),(hgap n).trans_le (hlen _)⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨a (p n),ha _,rfl⟩

#print axioms fan_comb_in_image

end InvariantsUniversality.Return.CountableSeparation
