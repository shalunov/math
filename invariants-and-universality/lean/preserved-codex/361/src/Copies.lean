import Depth
import Mathlib.SetTheory.Cardinal.SchroederBernstein

namespace SingleRows
open FirstOrder Function
variable {L : Language.{0,0}} {M N : L.Structure ℕ} {ξ η : Ordinal.{0}} {s : Node}

/-- Pair off the repeated children at one lower depth. The extra coordinate
stores a whole source address, so different witnesses never collide. -/
theorem Agree.copies (h : Agree M N ξ s) (lt : η < ξ) :
    ∃ e : (ℕ × ℕ) ≃ (ℕ × ℕ), ∀ p, Agree M N η ((p.1,(e p).1) :: s) := by
  obtain ⟨forth,back⟩ := ((agree_iff ..).mp h).2 ⟨η,lt⟩
  let f (p : ℕ × ℕ) := ((forth p.1).choose, Nat.pairEquiv p)
  let g (p : ℕ × ℕ) := ((back p.1).choose, Nat.pairEquiv p)
  have hf : Injective f := fun _ _ eq => Nat.pairEquiv.injective (congrArg Prod.snd eq)
  have hg : Injective g := fun _ _ eq => Nat.pairEquiv.injective (congrArg Prod.snd eq)
  obtain ⟨k,hk,ok⟩ := Embedding.schroeder_bernstein_of_rel hf hg
    (fun p q => Agree M N η ((p.1,q.1) :: s))
    (fun p => (forth p.1).choose_spec) (fun q => (back q.1).choose_spec)
  exact ⟨Equiv.ofBijective k hk,ok⟩

/-- At a countable depth, use numerical edge colors for all lower tests.
The top color supplies harmless padding even when the depth is zero. -/
theorem depth_colors (hc : (Set.Iic ξ).Countable) :
    ∃ d : ℕ → Ordinal.{0}, ∀ η ≤ ξ, ∃ i, d i = η := by
  let : Countable (Set.Iic ξ) := hc.to_subtype
  let : Nonempty (Set.Iic ξ) := ⟨⟨ξ,Set.self_mem_Iic⟩⟩
  obtain ⟨k,hk⟩ := exists_surjective_nat (Set.Iic ξ)
  refine ⟨fun i => (k i).val, fun η le => ?_⟩
  obtain ⟨i,hi⟩ := hk ⟨η,le⟩
  exact ⟨i,congrArg Subtype.val hi⟩

end SingleRows
