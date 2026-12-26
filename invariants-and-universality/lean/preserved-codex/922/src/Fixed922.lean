import Repair922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922


open RealTests
open TypicalConstantSelection (Hyperarithmetic)

def ConstantSelections (B : Set X) :=
  ∀ P : X → X → Prop, delta P → (∀ x y, (E B).r x y → P x = P y) → good P →
    ∃ a : X, Hyperarithmetic a ∧ ∀ x ∈ B, P x a

theorem constant_selections {J : Set ℕ} {L : ℕ → Q} {t : ℕ × S → Prop}
    (h : coIndex J t) (g : ∀ j ∈ J, GraphCode j (tags (L j))) (u : Supports (C J L)) :
    ConstantSelections (N t) := by
  intro P hp hi hg
  obtain ⟨ha,hb,hd,_,bi⟩ := projected_tests h g hp hi
  obtain ⟨Z,hz,hf,j,k⟩ := invariant_lift (field_simple ha) (field_simple hb) hd bi
  have hz' (x) (hx : x ∈ N t) : Prod.mk (proj x) ⁻¹' Z = {y | P x y} := by
    ext y
    exact ⟨fun z => of_not_not fun n => Set.disjoint_left.mp k
      (show (proj x,y) ∈ projected (N t) (fun i a => ¬P i a) from ⟨x,hx,rfl,n⟩) z,
      fun p => j (show (proj x,y) ∈ projected (N t) P from ⟨x,hx,rfl,p⟩)⟩
  have he : proj '' N t = C J L := common_image h g
  have hs (w) (hw : w ∈ C J L) : ∃ x, Prod.mk w ⁻¹' Z = {y | P x y} := by
    rw [← he] at hw
    obtain ⟨x,hx,rfl⟩ := hw
    exact ⟨x,hz' _ hx⟩
  obtain ⟨V,ve,vi,vl,e⟩ := enlarge (common_analytic h g) hz hf hg hs
  obtain ⟨a,ha,f⟩ := u V ve vi vl
  refine ⟨a,ha,fun x hx => ?_⟩
  have m : proj x ∈ C J L := he ▸ Set.mem_image_of_mem proj hx
  have n : a ∈ Prod.mk (proj x) ⁻¹' V := f _ m
  rw [e _ m,hz' _ hx] at n
  exact n

theorem fixed_domain :
    ∃ B : Set X, delta (E B).r ∧ ¬Smooth (E B) ∧ rc B ∧
      (∀ x y, (E B).r x y → x ∈ B → y ∈ B) ∧
      ¬Smooth (Setoid.comap (fun x : B => x.val) (E B)) ∧ ConstantSelections B := by
  obtain ⟨_,_,t,h,g,hc,hl,u⟩ := simultaneous_roster
  obtain ⟨_,_,_,_,_,f,d,_,i,_,_,m,n⟩ := domain_structure h g hc hl
  exact ⟨N t,d,n,f,i,m,constant_selections h g u⟩

end IU922
