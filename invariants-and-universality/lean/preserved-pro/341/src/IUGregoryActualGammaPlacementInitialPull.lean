import IUGregoryActualGammaFormulaPlacement
import IUGregoryWFInitialPhysicalInversion

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical

namespace ActualGammaFormulaPlacement

/-- Transport the exact actual formula occurrence to the normalized
well-founded part, through the same initial raw inclusion. The
generic real pair/atom inversion is reused. Only the conjunction
argument roster is chosen afresh, exactly on the old complete child
set with no new child or omitted member. -/
theorem pull_initial {E' E : ℕ→ℕ→Bool} {new old : ℕ→ℕ}
    (f : RawMembershipInitialEmbedding E' E) (hN : ∀ n,f.put (new n)=old n)
    {base d x : ℕ} {p : Formula (base+d)}
    (place : ActualGammaFormulaPlacement (E:=E) old base d p x) :
    ∀ a, f.put a=x → ActualGammaFormulaPlacement (E:=E') new base d p a := by
  induction place with
  | equality atom =>
    intro a ha
    exact .equality (f.pull_atom hN (by simpa only [ha,hN] using atom))
  | relation atom =>
    intro a ha
    exact .relation (f.pull_atom hN (by simpa only [ha,hN] using atom))
  | @negation d x y p pair _ ih =>
    intro a ha
    have h : ModelsSetPair (rawMem E) (f.put a) (old 1) y := ha.symm ▸ pair
    obtain ⟨b,hb⟩ := (f.pair_components_in_image h).2
    have hbPair : ModelsSetPair (rawMem E) (f.put a) (f.put (new 1)) (f.put b) := by
      simpa only [hN,hb] using h
    exact .negation (f.pull_pair hbPair) (ih b hb)
  | @existential d x y p pair _ ih =>
    intro a ha
    have h : ModelsSetPair (rawMem E) (f.put a) (old 2) y := ha.symm ▸ pair
    obtain ⟨b,hb⟩ := (f.pair_components_in_image h).2
    have hbPair : ModelsSetPair (rawMem E) (f.put a) (f.put (new 2)) (f.put b) := by
      simpa only [hN,hb] using h
    exact .existential (f.pull_pair hbPair) (ih b hb)
  | @conjunction d x c ps chart pair cover _ ih =>
    intro a ha
    have h : ModelsSetPair (rawMem E) (f.put a) (old 3) c := ha.symm ▸ pair
    obtain ⟨b,hb⟩ := (f.pair_components_in_image h).2
    have hbPair : ModelsSetPair (rawMem E) (f.put a) (f.put (new 3)) (f.put b) := by
      simpa only [hN,hb] using h
    have lifts (i : ℕ) : ∃ j,f.put j=chart i :=
      f.down (chart i) b (hb.symm ▸ (cover (chart i)).mpr ⟨i,rfl⟩)
    choose newChart read using lifts
    refine .conjunction newChart (f.pull_pair hbPair) ?_ (fun i=>ih i _ (read i))
    intro y
    constructor
    · intro hy
      have hOld : rawMem E (f.put y) c := hb ▸ (f.mem_iff y b).mp hy
      obtain ⟨i,he⟩ := (cover (f.put y)).mp hOld
      exact ⟨i,f.injective ((read i).trans he)⟩
    · rintro ⟨i,rfl⟩
      apply (f.mem_iff _ b).mpr
      rw [read i,hb]
      exact (cover (chart i)).mpr ⟨i,rfl⟩

end ActualGammaFormulaPlacement
end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.ActualGammaFormulaPlacement.pull_initial
