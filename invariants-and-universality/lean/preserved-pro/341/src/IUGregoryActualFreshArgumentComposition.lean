import IUGregoryActualFreshAbsoluteGraph

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def RawRunComposition {D : Type u} (R : D→D→Prop) (domain input map output : D) : Prop :=
  RawRunGraphOn R domain output ∧
    ∀ row,R row output→∃ a y b,ModelsSetPair R row a y ∧
      RawRunValue R input a b ∧ RawRunValue R map b y

namespace DeltaFormula


def rawRunComposedAtF {n : ℕ} (input map a y : Fin n) : DeltaFormula n :=
  bExists input (fun u i => bindActualPair i (fun v a' b =>
    (DeltaFormula.equal a' ((v ∘ u) a)).and (rawRunValue ((v ∘ u) map) b ((v ∘ u) y))))

def rawRunCompositionF {n : ℕ} (dom input map output : Fin n) : DeltaFormula n :=
  (rawRunGraphOn dom output).and
    (bAll output (fun u i => bindActualPair i (fun v a y =>
      rawRunComposedAtF ((v ∘ u) input) ((v ∘ u) map) a y)))


theorem realize_rawRunComposedAtF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (input map a y : Fin n) (t : Fin n→D) :
    (rawRunComposedAtF input map a y).realize R t ↔
      ∃ b,RawRunValue R (t input) (t a) b ∧ RawRunValue R (t map) b (t y) := by
  rw [rawRunComposedAtF,realize_bExists]
  have localRead (row : D) :
      (bindActualPair (Fin.last n) (fun v key mid=>
        (DeltaFormula.equal key ((v ∘ Fin.castSucc) a)).and
          (rawRunValue ((v ∘ Fin.castSucc) map) mid ((v ∘ Fin.castSucc) y)))).realize
        R (Fin.snoc t row) ↔
      ∃ key mid,ModelsSetPair R row key mid ∧ key=t a ∧ RawRunValue R (t map) mid (t y) := by
    refine (realize_bindActualPair_of_exactRead R _ _ _
      (fun key mid=>key=t a ∧ RawRunValue R (t map) mid (t y)) ?_).trans ?_
    · intro ss key rr mid
      simp [DeltaFormula.realize,realize_rawRunValue,Function.comp_apply]
    · rw [Fin.snoc_last]
  simp only [localRead]
  constructor
  · rintro ⟨row,hr,key,mid,hP,rfl,hMap⟩
    exact ⟨mid,⟨row,hr,hP⟩,hMap⟩
  · rintro ⟨mid,⟨row,hr,hP⟩,hMap⟩
    exact ⟨row,hr,t a,mid,hP,rfl,hMap⟩

theorem realize_rawRunCompositionF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (dom input map output : Fin n) (t : Fin n→D) :
    (rawRunCompositionF dom input map output).realize R t ↔
      RawRunComposition R (t dom) (t input) (t map) (t output) := by
  simp only [rawRunCompositionF,RawRunComposition,DeltaFormula.realize,realize_rawRunGraphOn,realize_bAll]
  refine and_congr_right' ?_
  apply forall_congr'
  intro row
  apply imp_congr_right
  intro _
  refine (realize_bindActualPair_of_exactRead R _ _ _
    (fun a y=>∃ b,RawRunValue R (t input) a b ∧ RawRunValue R (t map) b y) ?_).trans ?_
  · intro ss a rr y
    simp [realize_rawRunComposedAtF,Function.comp_apply]
  · simp only [Fin.snoc_last]
    constructor
    · rintro ⟨a,y,hPair,b,hIn,hOut⟩
      exact ⟨a,y,b,hPair,hIn,hOut⟩
    · rintro ⟨a,y,b,hPair,hIn,hOut⟩
      exact ⟨a,y,hPair,b,hIn,hOut⟩

end DeltaFormula

namespace OmegaStandard

theorem actual_argument_reindex_composition_iff
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega source target k input map output : ℕ}
    (H : OmegaStandard E nums omega) (args : Fin k→Fin source)
    (projection : Fin source→Fin target) (scalar : ℕ→ℕ)
    (projection_read : ∀ i : Fin source,scalar i.val=(projection i).val)
    (hInput : ModelsIndexGraph (rawMem E) (fun i : Fin k=>nums i) (fun i=>nums (args i)) input)
    (hMap : ModelsIndexGraph (rawMem E) nums (fun i=>nums (scalar i)) map) :
    RawRunComposition (rawMem E) (nums k) input map output ↔
      ModelsIndexGraph (rawMem E) (fun i : Fin k=>nums i)
        (fun i=>nums (projection (args i))) output := by
  let R := rawMem E
  let tgt (i : Fin k) := nums (projection (args i))
  have inj : Injective (fun i : Fin k=>nums i) := fun i j e=>Fin.ext (H.nat_injective e)
  have eqNum (i : Fin k) : nums (scalar (args i).val)=tgt i := by
    exact congrArg nums (projection_read (args i))
  have outputAt {a y b : ℕ} (i : Fin k) (ea : a=nums i)
      (before : RawRunValue R input a b) (after : RawRunValue R map b y) : y=tgt i := by
    subst a
    have e : b=nums (args i) := (hInput.runValue_iff inj i b).mp before
    subst b
    exact ((hMap.runValue_iff H.nat_injective (args i).val y).mp after).trans (eqNum i)
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i
      obtain ⟨y,row,hr,hP⟩ := h.1.2 (nums i) (H.member_nat_iff.mpr ⟨i,i.isLt,rfl⟩)
      obtain ⟨a',y',b,hP',hOld,hMoved⟩ := h.2 row hr
      obtain ⟨ea,ey⟩ := hP.components_unique hP'
      have outEq : y=tgt i := ey.trans (outputAt i ea.symm hOld hMoved)
      exact ⟨row,hr,by rw [outEq] at hP; exact hP⟩
    · intro row hr
      obtain ⟨x,v,hx,hP⟩ := h.1.1 row hr
      obtain ⟨j,hj,ex⟩ := H.member_nat_iff.mp hx
      let i : Fin k := ⟨j,hj⟩
      obtain ⟨a',y',b,hP',hOld,hMoved⟩ := h.2 row hr
      obtain ⟨ea,ey⟩ := hP.components_unique hP'
      have outEq : v=tgt i := ey.trans (outputAt i (ea.symm.trans ex) hOld hMoved)
      exact ⟨i,by rw [ex,outEq] at hP; exact hP⟩
  · intro h
    refine ⟨h.runOn_numeral_arity H,?_⟩
    intro row hr
    obtain ⟨i,hP⟩ := h.2 row hr
    exact ⟨nums i,tgt i,nums (args i),hP,hInput.1 i,
      (hMap.runValue_iff H.nat_injective (args i).val (tgt i)).mpr (eqNum i).symm⟩

theorem fresh_absolute_composition_iff
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega base depth k input map output : ℕ}
    (H : OmegaStandard E nums omega) (args : Fin k→Fin (base+depth))
    (hInput : ModelsIndexGraph (rawMem E) (fun i : Fin k=>nums i) (fun i=>nums (args i)) input)
    (hMap : ModelsIndexGraph (rawMem E) nums (fun i=>nums (freshAbsoluteIndex base i)) map) :
    RawRunComposition (rawMem E) (nums k) input map output ↔
      ModelsIndexGraph (rawMem E) (fun i : Fin k=>nums i)
        (fun i=>nums (insertFreshArgumentSlot base depth (args i))) output :=
  H.actual_argument_reindex_composition_iff args (insertFreshArgumentSlot base depth)
    (freshAbsoluteIndex base) (fun i=>(insertFreshArgumentSlot_val base depth i).symm) hInput hMap

end OmegaStandard
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawRunCompositionF
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.fresh_absolute_composition_iff
