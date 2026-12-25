import IU1853SectionDichotomy

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

/-- Check the disputed depth quantifier directly on the full binary
tree in two coordinates. Put a marker above each node at a distinct
height. The only excluded pairs are equal-height reads at a marker.
This checks the literal unrestricted interpretation of (2) to (3).
It is independent of the proof of 3.16. -/
theorem check_unrestricted_depth :
    ∃ (P : (Unit → BinNode) → BinNode → Prop) (X : Set BinNode),
      Normalized id id P ∧ NoAvoidProduct id id P ∧ Somewhere id X ∧
      ¬ SectionConclusion id id P (fun _ _ => True) 0 X := by
  let marker (x : BinNode) := padLevel (Nat.pair x.length (Encodable.encode x)) x
  let X := range marker
  let P (z : Unit → BinNode) (y : BinNode) := y ∈ X → (z ()).length ≠ y.length
  have hlen (x : BinNode) : (marker x).length = Nat.pair x.length (Encodable.encode x) :=
    padLevel_length (Nat.left_le_pair _ _)
  have uniqueHeight {x y : BinNode} (hx : x ∈ X) (hy : y ∈ X)
      (he : x.length = y.length) : x = y := by
    obtain ⟨v,rfl⟩ := hx
    obtain ⟨w,rfl⟩ := hy
    rw [hlen,hlen] at he
    exact congrArg marker (Encodable.encode_injective (Nat.pair_eq_pair.1 he).2)
  refine ⟨P,X,?_,?_,?_,?_⟩
  · intro j y hy l hj z hz
    have h1 : (z ()).length = l := hz ()
    have h2 : y.length = j := hy
    have h3 : ((z ()).take (j+1)).length = j+1 := by
      rw [List.length_take,h1,min_eq_left hj]
    constructor
    · intro _ _
      change ((z ()).take (j+1)).length ≠ y.length
      omega
    · intro _ _
      omega
  · intro d r t hr ht M Y _ _ hm hY
    obtain ⟨i,hi,hi'⟩ := hr ()
    obtain ⟨j,hj,hj'⟩ := ht
    obtain ⟨x,hx,_⟩ := hm () _ (padLevel_length (hi'.trans_le hi.le)) (padLevel_prefix _ _)
    have hz : InProduct M (fun _ => x) := by
      rintro ⟨⟩
      exact hx
    have children (u : Bool) : ∃ y ∈ Y,t ++ [u] <+: y := by
      have hl : (t ++ [u]).length ≤ d := by
        rw [List.length_append,hj']
        exact hj
      obtain ⟨y,hy,hp⟩ := hY _ (padLevel_length hl)
        ((List.prefix_append _ _).trans (padLevel_prefix _ _))
      exact ⟨y,hy,(padLevel_prefix _ _).trans hp⟩
    obtain ⟨y,hy,hpy⟩ := children false
    obtain ⟨w,hw,hpw⟩ := children true
    by_contra hh
    have hbad (v : BinNode) (hv : v ∈ Y) : v ∈ X ∧ x.length = v.length := by
      have h : ¬ P (fun _ => x) v := fun h => hh ⟨_,v,hz,hv,h⟩
      unfold P at h
      exact ⟨not_not.1 fun hn => h (fun hX => (hn hX).elim),not_not.1 fun hn => h (fun _ => hn)⟩
    obtain ⟨hyX,he⟩ := hbad y hy
    obtain ⟨hwX,he'⟩ := hbad w hw
    have heq := uniqueHeight hyX hwX (he.symm.trans he')
    subst w
    have hlt : (t ++ [false]).length ≤ (t ++ [true]).length := by simp
    have hpr := List.prefix_of_prefix_length_le hpy hpw hlt
    have eq := hpr.eq_of_length_le (by simp)
    simp at eq
  · exact ⟨fun y _ => ⟨y.length,rfl⟩,[],⟨0,rfl⟩,
      fun u _ _ => ⟨marker u,mem_range_self _,padLevel_prefix _ _⟩⟩
  · rintro ⟨n,Y,hYX,⟨_,t,_,hd⟩,hgood⟩
    let l := max n t.length
    obtain ⟨y,hy,hp⟩ := hd (padLevel l t) ⟨l,padLevel_length (le_max_right _ _)⟩
      (padLevel_prefix _ _)
    have hny : n ≤ y.length :=
      (le_max_left n t.length).trans ((padLevel_length (le_max_right n t.length)).symm.trans_le hp.length_le)
    apply hgood y hy
    let M (_ : Unit) := {x : BinNode | x.length = y.length}
    refine ⟨y.length,hny,trivial,M,fun _ _ h => h,?_,?_⟩
    · intro i u hu
      exact ⟨_,padLevel_length (hu.trans_le hny),padLevel_prefix _ _⟩
    · intro h
      obtain ⟨z,hz,_,hP⟩ := h (fun _ => []) (fun _ => rfl)
      exact hP (hYX hy) (hz ())

#print axioms check_unrestricted_depth

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
