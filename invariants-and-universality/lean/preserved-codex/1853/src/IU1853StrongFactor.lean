import IU1853StrongApproximation
import IU1853StrongTreeReader

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

/-- Inclusion of the actual sets of nodes already gives a strong
embedding in the coordinates of the larger tree. -/
theorem factor_subtree {S T : Tree} (h : Subtree S T) : ∃ R : Tree, S = compose T R := by
  have hpre (x : BinNode) : ∃ y, T.val y = S.val x := h (mem_range_self x)
  choose r hr using hpre
  have hi : Injective r := by
    intro x y he
    exact S.property.1 ((hr x).symm.trans ((congrArg T.val he).trans (hr y)))
  have hd : PreservesDirections r := by
    intro x y i hx
    apply T.property.pullback_direction
    rw [hr,hr]
    exact S.property.2.1 x y i hx
  have hh (x : BinNode) : height T (r x).length = height S x.length := by
    rw [← height_eq,hr,height_eq]
  let l (n : ℕ) := (r (List.replicate n false)).length
  have hl (n : ℕ) : height T (l n) = height S n := by
    simpa only [l,List.length_replicate] using hh (List.replicate n false)
  have hs : StrictMono l := by
    intro m n hmn
    apply (height_strict T).lt_iff_lt.1
    rw [hl,hl]
    exact height_strict S hmn
  have he (x : BinNode) : (r x).length = l x.length :=
    (height_strict T).injective ((hh x).trans (hl _).symm)
  refine ⟨⟨r,hi,hd,l,hs,he⟩,Subtype.ext ?_⟩
  exact funext fun x => (hr x).symm

/-- Agreement through the prescribed finite approximation translates
to the identity on those addresses in the factor. -/
theorem factor_refinement {S T : Tree} {n : ℕ} (h : Refines n S T) :
    ∃ R : Tree, S = compose T R ∧ ∀ x : BinNode, x.length < n → R.val x = x := by
  obtain ⟨R,hr⟩ := factor_subtree h.1
  refine ⟨R,hr,?_⟩
  intro x hx
  apply T.property.1
  have he := h.2 x hx
  rw [hr] at he
  exact he

#print axioms factor_subtree
#print axioms factor_refinement

end InvariantsUniversality.Return.CountableSeparation.Milliken
