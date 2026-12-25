import Plan
import Local

open Set

namespace LS

/-- The patch dichotomy of lines 1138–1141 and 1155–1166. In the infinite
case, avoid both the forbidden columns and any further finite list. In the
singleton case, both lists are empty. If the first alternative fails, the
second works on the whole space. -/
theorem dichotomy {J : Type} [Nonempty J] (hJ : Finite J → Subsingleton J)
    {Y : Type*} (f : X J → Y) :
    (∃ U, Patch U ∧ ∀ K : Finset J, (Finite J → K = ∅) →
      ∃ j ∉ K, U ⊆ closure (good f j)) ∨
    (∃ U, Patch U ∧ ∀ W, Patch W → W ⊆ U → ∀ K : Finset J, (Finite J → K = ∅) →
      ∃ j ∉ K, ∃ x ∈ W, x ∈ bad f j) := by
  classical
  rcases finite_or_infinite J with hfin | hinf
  · obtain ⟨j⟩ := ‹Nonempty J›
    by_cases hg : (good f j).Nonempty
    · exact Or.inl ⟨good f j,⟨isOpen_good _ _,hg⟩,fun K hK =>
        ⟨j,by simp [hK hfin],subset_closure⟩⟩
    · have he : good f j = ∅ := Set.not_nonempty_iff_eq_empty.mp hg
      have hb (k : J) : bad f k = univ := by
        rw [(hJ hfin).elim k j]
        simp [bad,he]
      right
      refine ⟨univ,⟨isOpen_univ,univ_nonempty⟩,?_⟩
      intro W hw _ K hk
      obtain ⟨x,hx⟩ := hw.2
      exact ⟨j,by simp [hk hfin],x,hx,by simp [hb]⟩
  · apply or_iff_not_imp_left.mpr
    intro h
    refine ⟨univ, ⟨isOpen_univ, univ_nonempty⟩, ?_⟩
    intro W hw _ K _
    by_contra hno
    apply h
    refine ⟨W,hw,?_⟩
    intro B _
    obtain ⟨j,hj⟩ := Finset.exists_notMem (K ∪ B)
    simp only [Finset.mem_union, not_or] at hj
    refine ⟨j,hj.2,?_⟩
    intro x hx
    exact Classical.byContradiction fun hbad => hno ⟨j,hj.1,x,hx,hbad⟩

end LS
