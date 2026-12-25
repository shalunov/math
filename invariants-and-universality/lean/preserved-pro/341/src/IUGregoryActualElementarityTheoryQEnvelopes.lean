import IUGregoryActualElementarityOneCertificate
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

namespace DeltaFormula

def actualElementarityAtSourceWidthF : DeltaFormula 5 :=
  bindActualNumeralF 0 0 (fun a z=>bindActualNumeralF 1 (a 0) (fun b o=>
    bindActualNumeralF 2 ((b ∘ a) 0) (fun c two=>bindActualNumeralF 3 ((c ∘ b ∘ a) 0) (fun d three=>
      bindActualNumeralF 4 ((d ∘ c ∘ b ∘ a) 0) (fun e four=>
        bindActualNumeralF 5 ((e ∘ d ∘ c ∘ b ∘ a) 0) (fun f five=>
          actualElementarityCertificateF ((f ∘ e ∘ d ∘ c ∘ b ∘ a) 0) ((f ∘ e ∘ d ∘ c ∘ b) z)
            ((f ∘ e ∘ d ∘ c) o) ((f ∘ e ∘ d) two) ((f ∘ e) three)
            (f four) five ((f ∘ e ∘ d ∘ c ∘ b ∘ a) 3)
            ((f ∘ e ∘ d ∘ c ∘ b ∘ a) 2) ((f ∘ e ∘ d ∘ c ∘ b ∘ a) 4)))))))

def actualElementarityTheoryQ : DeltaFormula 5 :=
  (isActualNumeralF 0 0 1).and ((DeltaFormula.mem 3 0).and actualElementarityAtSourceWidthF)

theorem realize_actualElementarityAtSourceWidthF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ}
    {omega : ℕ} (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    (width out sourceWidth cert : ℕ) :
    actualElementarityAtSourceWidthF.realize (rawMem E) ![omega,width,out,sourceWidth,cert] ↔
      (actualElementarityCertificateF 0 1 2 3 4 5 6 7 8 9).realize (rawMem E)
        (![omega,nums 0,nums 1,nums 2,nums 3,nums 4,nums 5,sourceWidth,out,cert] : Fin 10→ℕ) := by
  unfold actualElementarityAtSourceWidthF
  rw [realize_bindActualNumeralF H ext 0 _ _ _ rfl,realize_bindActualNumeralF H ext 1 _ _ _ rfl,
      realize_bindActualNumeralF H ext 2 _ _ _ rfl,realize_bindActualNumeralF H ext 3 _ _ _ rfl,
      realize_bindActualNumeralF H ext 4 _ _ _ rfl,realize_bindActualNumeralF H ext 5 _ _ _ rfl]
  rw [realize_actualElementarityCertificateF H ext _ _ _ _ _ _ _ _ _ _ _ rfl,
    realize_actualElementarityCertificateF H ext 0 1 2 3 4 5 6 7 8 9 _ rfl]
  simp only [Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last] <;> rfl

theorem realize_actualElementarityTheoryQ {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ}
    {omega : ℕ} (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    (width out sourceWidth cert : ℕ) :
    actualElementarityTheoryQ.realize (rawMem E) ![omega,width,out,sourceWidth,cert] ↔
      width=nums 0 ∧ rawMem E sourceWidth omega ∧
      (actualElementarityCertificateF 0 1 2 3 4 5 6 7 8 9).realize (rawMem E)
        (![omega,nums 0,nums 1,nums 2,nums 3,nums 4,nums 5,sourceWidth,out,cert] : Fin 10→ℕ) := by
  unfold actualElementarityTheoryQ
  rw [DeltaFormula.realize,realize_isActualNumeralF H ext 0 0 1 _ rfl]
  rw [DeltaFormula.realize,realize_actualElementarityAtSourceWidthF H ext width out sourceWidth cert]
  rfl

end DeltaFormula

namespace OmegaStandard

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary : ℕ}
variable (H : OmegaStandard E nums omega)
variable (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
variable (rawWF : WellFounded (rawMem E)) (wf : WellFounded B.Depends)
variable (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
variable (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
variable (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)

include H ext rawWF wf parser tags hn hb hnb in
theorem actual_elementarity_theory_q_sound {width out sourceWidth cert : ℕ}
    (h : DeltaFormula.actualElementarityTheoryQ.realize (rawMem E) ![omega,width,out,sourceWidth,cert]) :
    width=nums 0 ∧ ∃ (n : ℕ) (p : Formula n),
      p∈(RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective).formulas n ∧
      ∃ A : ActualMarkedFormulaRead.{u} (E:=E) nums B p.finitePairElementarity,A.root=out := by
  let R := rawMem E
  obtain ⟨zero,hN,source⟩ := (DeltaFormula.realize_actualElementarityTheoryQ H ext width out sourceWidth cert).mp h
  obtain ⟨n,rfl⟩ := (H.2.2 _).mp hN
  let t : Fin 10→ℕ := ![omega,nums 0,nums 1,nums 2,nums 3,nums 4,nums 5,nums n,out,cert]
  obtain ⟨_,_,r,_,_,hRead⟩ := (DeltaFormula.realize_actualElementarityCertificateF H ext
    0 1 2 3 4 5 6 7 8 9 t rfl).mp source
  let v : Fin 36→ℕ := Fin.append (![omega,nums 0,nums 1,nums 2,nums 3,nums 4,nums 5,nums n,out] : Fin 9→ℕ) r
  have result := H.actual_elementarity_register_sound ext rawWF wf parser tags hn hb hnb
    v rfl rfl rfl rfl rfl rfl rfl rfl hRead
  exact ⟨zero,n,_,result.1,result.2⟩

include H ext rawWF wf parser tags hn hb hnb in
theorem actual_elementarity_theory_q_from_physical {n root : ℕ}
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E))
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E))
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 root)
    (mark : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (root+4)) :
    ∃ out cert,DeltaFormula.actualElementarityTheoryQ.realize (rawMem E) ![omega,nums 0,out,nums n,cert] ∧
      ∃ A : ActualMarkedFormulaRead.{u} (E:=E) nums B
        (B.markedSelectedFormula wf nums n root).finitePairElementarity,A.root=out := by
  let R := rawMem E
  have empty (a : ℕ) : ¬R a (nums 0) := fun h=>Bool.false_ne_true ((H.1 a).symm.trans h)
  obtain ⟨v,om,z,o,two,three,four,five,width,original,hRead⟩ :=
    H.actual_elementarity_register_exists ext rawWF wf parser tags hn hb hnb pair ins coll sep union typed mark
  have result := H.actual_elementarity_register_sound ext rawWF wf parser tags hn hb hnb
    v om z o two three four five width hRead
  let r (i : Fin 27) := v (Fin.natAdd 9 i)
  obtain ⟨g,hG⟩ := actual_finite_index_graph R (nums 0) empty ins pair (fun i : Fin 27=>nums (i.val+9)) r
  obtain ⟨s,hs⟩ := actual_finite_member_set R (nums 0) empty ins r
  obtain ⟨cert,hCert⟩ := pair g s
  let t : Fin 10→ℕ := ![omega,nums 0,nums 1,nums 2,nums 3,nums 4,nums 5,nums n,v 8,cert]
  have aligned : Fin.append (![omega,nums 0,nums 1,nums 2,nums 3,nums 4,nums 5,nums n,v 8] : Fin 9→ℕ) r = v := by
    funext i
    fin_cases i <;> first
    | exact om.symm
    | exact z.symm
    | exact o.symm
    | exact two.symm
    | exact three.symm
    | exact four.symm
    | exact five.symm
    | exact width.symm
    | rfl
  have packet := (DeltaFormula.realize_actualElementarityCertificateF H ext 0 1 2 3 4 5 6 7 8 9 t rfl).mpr
    ⟨g,s,r,hCert,fun i=>⟨(hs _).mpr ⟨i,rfl⟩,hG.1 i⟩,(congrArg (fun xs => DeltaFormula.actualElementarityRegisterF.realize (rawMem E) xs) aligned).mpr hRead⟩
  exact ⟨v 8,cert,(DeltaFormula.realize_actualElementarityTheoryQ H ext (nums 0) (v 8) (nums n) cert).mpr
    ⟨rfl,(H.2.2 _).mpr ⟨n,rfl⟩,packet⟩,by rw [← original]; exact result.2⟩

end OmegaStandard
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_elementarity_theory_q_sound
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_elementarity_theory_q_from_physical
