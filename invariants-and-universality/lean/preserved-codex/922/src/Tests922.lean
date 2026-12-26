import Bad922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

open IU923 (natTag)
open TypicalConstantSelection (Tree LightfaceDelta11)
open Compact (obstruction inhabitedTest)

def sectionTree (t : Bool) (v : X) : Tree := fun p => side t v p.1 p.2

def compactBad (v : X) :=
  obstruction (sectionTree true v) (sectionTree false v) ∨
    ¬inhabitedTest (sectionTree true v) (sectionTree false v)

theorem compact_proj : IU923.proj id compactBad := by
  have ar (t : Bool) : JPCube.Effective.Ar (fun r => sectionTree t (IU923.tape 0 r)) :=
    side_ar t
  exact (Compact.has_obstruction (U := sectionTree true) (N := sectionTree false)
    (ar true) (ar false)).or (Compact.no_point (U := sectionTree true) (N := sectionTree false)
      (ar true) (ar false))

def compactGood (P : Set (W × X)) (x : W) :=
  (Prod.mk x ⁻¹' P).Nonempty ∧ IsSigmaCompact (Prod.mk x ⁻¹' P)

theorem compact_spec {e : ℕ} (he : Valid e) (x : X) :
    compactBad (natTag id (x,e)) ↔ ¬ compactGood (field e) (array x) := by
  let p := natTag id (x,e)
  have t : Compact.represents (sectionTree true p) (Prod.mk (array x) ⁻¹' field e) := by
    intro y
    change (array x,y) ∈ field e ↔ y ∈ supports (side true (natTag id (x,e)))
    rw [side_eq he]
    simp
  have v : Compact.represents (sectionTree false p) (Prod.mk (array x) ⁻¹' field e)ᶜ :=
    fun y => (Set.ext_iff.mp (support_eq he x) y).symm
  rw [compactGood,Compact.criterion t v,not_and_or,not_not]
  rfl

theorem compact_code : ∃ t, coIndex {e | Valid e ∧ ∀ w, compactGood (field e) w} t := by
  obtain ⟨t,ht,g⟩ := proj_index (IU923.proj.exists_real (c := probe)
    (compact_proj.comp (natTag id)))
  apply co_of_an
  apply an_eqv (an_or (fails_an invalid_pr) (nat_analytic ⟨t,ht,g⟩))
  intro x _
  have a : fails invalidCheck (x 0) ↔ ¬Valid (x 0) := by
    rw [valid_lightface]
    simp only [fails,not_forall,not_exists,Bool.not_eq_false]
    rfl
  change (fails invalidCheck (x 0) ∨ ¬¬∃ b, compactBad (natTag id (b,x 0))) ↔
    ¬(Valid (x 0) ∧ ∀ w, compactGood (field (x 0)) w)
  by_cases h : Valid (x 0)
  · simp only [a,h,true_and,not_true_eq_false,false_or,compact_spec h,not_not,not_forall]
    exact ⟨fun ⟨v,hv⟩ => ⟨array v,hv⟩,fun ⟨w,hw⟩ =>
      ⟨flat w,by simpa only [array_flat] using hw⟩⟩
  simp [a,h]

theorem compact_analytic {P : Set (W × X)} (hp : LightfaceDelta11 P) :
    analytic {w | ¬compactGood P w} := by
  obtain ⟨e,he,g⟩ := array_index hp
  have f : field e = P := Set.ext fun p => g p.1 p.2
  obtain ⟨c,hc⟩ := IU923.PR.of_natPrimrec (Primrec.nat_iff.mp (Primrec.const e))
  have d : IU923.proj id (fun x => compactBad (natTag id (x,e))) :=
    (compact_proj.comp (fun x : X => natTag id (x,e))).recode (.pair .ident c)
      (by intros; simp [natTag,IU923.pairB,hc])
  obtain ⟨_,ht,a⟩ := IU923.Basis.to_projection
    (S := {x | compactBad (natTag id (x,e))}) d
  refine ⟨_,ht,fun w => ?_⟩
  have s (x : X) (n : ℕ) : TypicalConstantSelection.pref x n = pref x n := rfl
  simpa only [Set.mem_ofPred_eq,s,compact_spec he,array_flat,f] using a (flat w)

end IU922
