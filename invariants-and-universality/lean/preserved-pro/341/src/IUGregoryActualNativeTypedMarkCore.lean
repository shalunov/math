import IUGregoryActualDirectPhysicalChildSets
import IUGregoryActualDirectParserPhysicalSchema
import IUGregoryActualOriginalMarkedSymbolTest

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def FixedLowerTypedMarkedKey (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) (B : RawBank) (base root : ℕ) : Prop :=
  ∃ d,TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base d root ∧
    B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+d) (root+4)

theorem FixedLowerTypedMarkedKey.below
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega base p a : ℕ}
    (H : OmegaStandard E nums omega)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (h : FixedLowerTypedMarkedKey E nums B base p)
    (step : DirectPhysicalChild (rawMem E) (nums 1) (nums 2) (nums 3) a p) :
    FixedLowerTypedMarkedKey E nums B base a := by
  have ne (i j : ℕ) (e : i≠j) : nums i≠nums j := fun eq=>e (H.nat_injective eq)
  obtain ⟨depth,typed,marked⟩ := h
  revert marked
  cases typed with
  | atomNode tape =>
    intro _
    obtain ⟨g,⟨mid,tail,hp,_,_⟩,_⟩ := tape
    rw [DirectPhysicalChild.at_pair hp] at step
    simp [ne 0 1 (by decide),ne 0 2 (by decide),ne 0 3 (by decide)] at step
  | @negNode d root body hp tb =>
    intro marked
    have eq : a=body := by
      rw [DirectPhysicalChild.at_pair hp] at step
      simpa [ne 1 3 (by decide)] using step
    subst a
    have head := (parser.2 (base+depth) p).2.1 body hp
    exact ⟨depth,tb,marked.below (by simp only [RawBank.Depends,head])⟩
  | @binderNode d root body hp tb =>
    intro marked
    have eq : a=body := by
      rw [DirectPhysicalChild.at_pair hp] at step
      simpa [ne 2 3 (by decide)] using step
    subst a
    have head := (parser.2 (base+depth) p).2.2.1 body hp
    have smaller : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+depth+1) (body+4) :=
      marked.below (by simp only [RawBank.Depends,head])
    exact ⟨depth+1,tb,by simpa only [Nat.add_assoc] using smaller⟩
  | @allNode d root children hp tb =>
    intro marked
    have ha : rawMem E a children := by
      rw [DirectPhysicalChild.at_pair hp] at step
      simpa [ne 3 1 (by decide),ne 3 2 (by decide)] using step
    obtain ⟨head,childIndex⟩ := (parser.2 (base+depth) p).2.2.2.1 children hp
    have shape : B.Depends (base+depth,a+4) (base+depth,p+4) := by
      simp only [RawBank.Depends,head]
      exact ⟨a,by simp [childIndex a,ha]⟩
    exact ⟨depth,tb a ha,marked.below shape⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.FixedLowerTypedMarkedKey.below
