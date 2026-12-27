import IntegralTransport1636

/-! A directed set of conditions in the ambient universe always
misses an explicit dense open set from the same universe. This rules
out evaluating the product through any such set of conditions while
quantifying over the full ambient ground. -/
noncomputable section
namespace IU.Model1636.Integral
open Steps Cardinal EastonGround IU1631 IU1632 IU1633 DeltaCount
open scoped Classical
variable {P : Type} [Preorder P] {F : Table P} {e : Roster}

theorem missed_open (G : Set (Pair F e)) (hd : DirectedOn (· ≥ ·) G) :
    ∃ D : Set (Pair F e), (∀ p, ∃ q ≤ p, q ∈ D) ∧
      (∀ p ∈ D, ∀ q ≤ p, q ∈ D) ∧ Disjoint G D := by
  let a := zeroColor uncountable_lam.le
  let bit := Pair.real F e a
  let x (j : ℕ) := decide (∃ r ∈ G, condition r ≤ bit j)
  let D := {p : Pair F e | ∃ j, condition p ≤ lit (bit j) (!(x j))}
  refine ⟨D,?_,?_,Set.disjoint_left.mpr ?_⟩
  · intro p
    obtain ⟨j,hj⟩ := (p.data.bits.image fun z => z.1.2).exists_notMem
    obtain ⟨q,hqp,_,h⟩ := p.insertAt a j (fun _ h => hj (Finset.mem_image_of_mem _ h)) (!(x j))
    exact ⟨q,hqp,j,h⟩
  · rintro p ⟨j,h⟩ q hqp
    exact ⟨j,(condition_mono hqp).trans h⟩
  · rintro p hp ⟨j,h⟩
    by_cases he : ∃ r ∈ G, condition r ≤ bit j
    · have hu : condition p ≤ (bit j)ᶜ := by simp [x,he,lit] at h; exact h
      obtain ⟨r,hr,hb⟩ := he
      obtain ⟨s,_,hsp,hsr⟩ := hd p hp r hr
      exact positive s (bot_unique ((le_inf ((condition_mono hsr).trans hb)
        ((condition_mono hsp).trans hu)).trans inf_compl_eq_bot.le))
    · exact he ⟨p,hp,by simpa [x,he,lit] using h⟩

end IU.Model1636.Integral
