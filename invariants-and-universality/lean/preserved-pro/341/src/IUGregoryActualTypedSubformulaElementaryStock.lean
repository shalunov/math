import IUGregoryActualTypedSubformulaFragmentStock
import IUGregoryActualOriginalDirectSetCodesSigned
import IUGregoryActualDirectSetTruthValueUniqueness
import IUGregoryActualOriginalLiteralSyntaxTags
import IUGregoryActualOriginalAddressEqualityTape
import Lean.Elab.Tactic.Omega

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment
namespace RawBank

private def supportThree : (n : ℕ)→Formula n
  | 0 => supportTruth 0
  | _+1 => .equal 0 0

private def supportOne (n : ℕ) : Formula n :=
  .existsOne (.neg (.equal 0 0))

private theorem HasTrueSupport.codes1 {D : RawBank} (hD : D.HasTrueSupport) (n : ℕ) :
    D.Codes 1 (supportOne n) :=
  .existsOne (hD n (1:Fin 4))
    (.neg (hD (n+1) (2:Fin 4)) (.equal (hD (n+1) (3:Fin 4))))

private theorem HasTrueSupport.codes3 {D : RawBank} (hD : D.HasTrueSupport) (n : ℕ) :
    D.Codes 3 (supportThree n) := by
  cases n with
  | zero => exact .neg (hD 0 (3:Fin 4)) (hD.codes1 0)
  | succ n => exact .equal (hD (n+1) (3:Fin 4))

private theorem HasTrueSupport.codes2 {D : RawBank} (hD : D.HasTrueSupport) (n : ℕ) :
    D.Codes 2 (supportThree n).neg :=
  .neg (hD n (2:Fin 4)) (hD.codes3 n)

private theorem supportThree_true {X : Type u} (I : RelationTape X) (n : ℕ) (t : Fin n→X) :
    (supportThree n).realize I t := by
  cases n with
  | zero => exact supportTruth_true I 0 t
  | succ _ => rfl

/-- Every auxiliary child tests only a fixed logical truth value, not
an unexamined extra relation. In particular this remains exact when
the old and new carriers are empty or have different sizes. -/
theorem formulaOfWF_support_value {X : Type u} {D : RawBank} (wf : WellFounded D.Depends)
    (hD : D.HasTrueSupport) (I : RelationTape X) (n i : ℕ) (hi : i<4) (t : Fin n→X) :
    (D.formulaOfWF wf n i).realize I t ↔ i=0 ∨ i=3 := by
  have eq : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases eq with rfl|rfl|rfl|rfl
  · rw [(D.formulaOfWF_codes wf n 0).read_unique (hD.codes0 n)]
    simp [supportTruth_true]
  · rw [(D.formulaOfWF_codes wf n 1).read_unique (hD.codes1 n)]
    simp [supportOne,Formula.realize]
  · rw [(D.formulaOfWF_codes wf n 2).read_unique (hD.codes2 n)]
    simp [Formula.realize,supportThree_true]
  · rw [(D.formulaOfWF_codes wf n 3).read_unique (hD.codes3 n)]
    simp [supportThree_true]

/-- Agreement on every literal typed raw formula at every old
assignment yields genuine elementarity for the whole actual
subformula fragment, including its pure logical support. No
independent semantic agreement on an arbitrary larger fragment is
added. -/
theorem typedSubformulaFragment_elementary
    {X Y : Type u} {E : ℕ→ℕ→Bool} {ns : ℕ→ℕ} {ω : ℕ} {D : RawBank}
    (wf : WellFounded D.Depends)
    (hD : D.ValidDirectParser E ns (ns 0) (ns 1) (ns 2) (ns 3))
    (hΩ : OmegaStandard E ns ω) (hPair : ExactRawPairing (rawMem E))
    (I : RelationTape X) (J : RelationTape Y) (old : X→Y)
    (agree : ∀ base d x,
      TypedDirectSetCode (E:=E) ns (ns 0) (ns 1) (ns 2) (ns 3) base d x →
      ∀ (t : Fin (base+d)→X) b,
        DirectSetTruth (E:=E) ns (ns 0) (ns 1) (ns 2) (ns 3) base I d x t b ↔
          DirectSetTruth (E:=E) ns (ns 0) (ns 1) (ns 2) (ns 3) base J d x (old∘t) b) :
    ∀ n (p : Formula n), p∈(typedSubformulaFragment wf hD).formulas n →
      ∀ t : Fin n→X,p.realize I t ↔ p.realize J (old∘t) := by
  obtain ⟨_,tags,hn,hb,hnb⟩ := hΩ.literal_syntax_tags hPair
  intro n p hp t
  obtain ⟨i,hi,rfl⟩ := hp
  rcases hi with hAux|⟨base,d,x,rfl,rfl,ht⟩
  · exact (formulaOfWF_support_value wf hD.1 I _ _ hAux t).trans
      (formulaOfWF_support_value wf hD.1 J _ _ hAux (old∘t)).symm
  · obtain ⟨h,code,read⟩ := TypedDirectSetCode.rawCodes_signed.{u} ht hD
    rw [(D.formulaOfWF_codes wf (base+d) (x+4)).read_unique code]
    have exactRead (A : Type u) (R : RelationTape A) (s : Fin (base+d)→A) :
        DirectSetTruth (E:=E) ns (ns 0) (ns 1) (ns 2) (ns 3) base R d x s true ↔
          h.realize R s := by
      constructor
      · intro truth
        by_contra no
        have f := read A R s false ⟨fun e=>False.elim (Bool.false_ne_true e),fun e=>(no e).elim⟩
        exact Bool.false_ne_true (truth.value_unique hΩ tags hn hb hnb false f).symm
      · intro yes
        exact read A R s true ⟨fun _=>yes,fun _=>rfl⟩
    exact (exactRead X I t).symm.trans ((agree base d x ht t true).trans (exactRead Y J (old∘t)))

end RawBank
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.RawBank.formulaOfWF_support_value
#print axioms InvariantsUniversality.GregoryFragment.RawBank.typedSubformulaFragment_elementary
