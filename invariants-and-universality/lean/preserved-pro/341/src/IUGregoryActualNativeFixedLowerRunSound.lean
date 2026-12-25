import IUGregoryActualNativeFixedLowerRunCompleteness
import IUGregoryActualBoundedTypedConnectiveTruth
import IUGregoryActualOriginalAddressEqualityTape
import IUGregoryActualCanonicalFormulaRepresentatives

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def FixedLowerOriginalTapeAgreement {D : Type u} (nums : ℕ→ℕ)
    (old expanded : RelationTape D) : Prop :=
  ∀ k l (t : Fin k→D),RawBank.OriginalNumeralSymbol nums k (nums l) →
    (expanded k (nums (fixedLowerNumeralLabel l)) t ↔ old k (nums l) t)

def FixedLowerTypedReadback {D : Type u} (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) (B : RawBank)
    (base : ℕ) (I J : RelationTape D) (x y : ℕ) : Prop :=
  ∀ d,
    TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base d x →
    B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+d) (x+4) →
    TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base d y ∧
    B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+d) (y+4) ∧
    ∀ t : Fin (base+d)→D,
      OriginalPhysicalTrue (E:=E) nums base J d y t ↔ OriginalPhysicalTrue (E:=E) nums base I d x t

namespace FixedLowerTypedReadback

variable {D : Type u} {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary : ℕ}
variable (H : OmegaStandard E nums omega)
variable (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
variable (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
variable (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
variable (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
variable {base : ℕ} {I J : RelationTape D}

include H ext parser tags hn hb hnb in
theorem local_sound (agreement : FixedLowerOriginalTapeAgreement nums I J)
    {x c g y w : ℕ}
    (step : RawFixedLowerLocalStep (rawMem E) omega (nums 0) (nums 1) (nums 2) (nums 3) x c g y w)
    (graph : RawRunGraphOn (rawMem E) c g)
    (small : ∀ z v,RawRunValue (rawMem E) g z v→FixedLowerTypedReadback E nums B base I J z v) :
    FixedLowerTypedReadback E nums B base I J x y := by
  let R := rawMem E
  have ne (i j : ℕ) (e : i≠j) : nums i≠nums j := fun eq=>e (H.nat_injective eq)
  intro depth typed marked
  revert marked
  cases typed with
  | @atomNode d root k raw args stamp =>
    intro marked
    have oldHead := (parser.2 (base+depth) x).1 k raw args stamp
    have oldMark : RawBank.OriginalNumeralSymbol nums k raw := marked.root oldHead
    obtain ⟨argGraph,⟨mid,data,hX,hMid,hData⟩,hArgs⟩ := stamp
    rcases step with ⟨_,oldFront,oldLabel,newFront,newLabel,sameData,hOld,hOL,hNew,hNL,hShift⟩|
      ⟨_,hNeg,_,_,_⟩|⟨_,hB,_,_,_⟩|⟨⟨hAll,_⟩,_⟩
    · have middle : oldFront=mid := (hOld.components_unique hX).2
      have hOL' : ModelsSetPair R mid oldLabel sameData := middle ▸ hOL
      obtain ⟨labelEq,dataEq⟩ := hOL'.components_unique hMid
      have numeric : ∃ l,raw=nums l := by
        rcases oldMark with ⟨j,hj⟩|⟨h0,_⟩
        · exact ⟨j+1,hj.symm⟩
        · exact ⟨0,h0⟩
      obtain ⟨l,rfl⟩ := numeric
      have newEq : newLabel=nums (fixedLowerNumeralLabel l) := by
        apply (H.fixed_lower_symbol_exact ext l newLabel).mp
        simpa only [labelEq] using hShift
      have payload : ModelsSetPair R newFront (nums (fixedLowerNumeralLabel l)) data :=
        newEq ▸ dataEq ▸ hNL
      have newAtom : TypedRawAtomTape (E:=E) nums y (nums 0) (nums (fixedLowerNumeralLabel l)) args :=
        ⟨argGraph,⟨newFront,data,hNew,payload,hData⟩,hArgs⟩
      have newMark : RawBank.OriginalNumeralSymbol nums k (nums (fixedLowerNumeralLabel l)) := by
        cases l with
        | zero => simpa [fixedLowerNumeralLabel] using oldMark
        | succ l =>
          refine Or.inl ⟨l+5,?_⟩
          have shifted : fixedLowerNumeralLabel (Nat.succ l) = Nat.succ l + 5 :=
            ite_eq_right (Nat.succ_ne_zero l)
          exact congrArg nums ((show (l + 5) + 1 = Nat.succ l + 5 from rfl).trans shifted.symm)
      refine ⟨.atomNode newAtom,RawBank.mark_physical_atom parser newAtom newMark,?_⟩
      intro t
      rw [OriginalPhysicalTrue.atom_exact H tags hn hb hnb newAtom J t,
        OriginalPhysicalTrue.atom_exact H tags hn hb hnb
          (show TypedRawAtomTape (E:=E) nums x (nums 0) (nums l) args from
            ⟨argGraph,⟨mid,data,hX,hMid,hData⟩,hArgs⟩) I t]
      exact agreement k l (t∘args) oldMark
    · exact (ne 0 1 (by decide) (hX.components_unique hNeg).1).elim
    · exact (ne 0 2 (by decide) (hX.components_unique hB).1).elim
    · exact (ne 0 3 (by decide) (hX.components_unique hAll).1).elim
  | @negNode d root child hX oldTyped =>
    intro marked
    rcases step with ⟨_,_,_,_,_,_,hAtom,_,_,_,_⟩|⟨b,hN,_,hv,hY⟩|
      ⟨_,hB,_,_,_⟩|⟨⟨hAll,_⟩,_⟩
    · exact (ne 1 0 (by decide) (hX.components_unique hAtom).1).elim
    · have hEq : child=b := (hX.components_unique hN).2
      have hv' : RawRunValue R g child w := hEq.symm ▸ hv
      have head := (parser.2 (base+depth) x).2.1 child hX
      have oldMark := marked.below (m:=base+depth) (j:=child+4) (by simp only [RawBank.Depends,head])
      obtain ⟨newTyped,newMark,read⟩ := small child w hv' depth oldTyped oldMark
      refine ⟨.negNode hY newTyped,RawBank.mark_actual_unary_wrapper false parser hY newMark,?_⟩
      intro t
      rw [OriginalPhysicalTrue.neg_exact H parser tags hn hb hnb hY newTyped J t,
        OriginalPhysicalTrue.neg_exact H parser tags hn hb hnb hX oldTyped I t]
      exact not_congr (read t)
    · exact (ne 1 2 (by decide) (hX.components_unique hB).1).elim
    · exact (ne 1 3 (by decide) (hX.components_unique hAll).1).elim
  | @binderNode d root child hX oldTyped =>
    intro marked
    rcases step with ⟨_,_,_,_,_,_,hAtom,_,_,_,_⟩|⟨_,hN,_,_,_⟩|
      ⟨b,hB,_,hv,hY⟩|⟨⟨hAll,_⟩,_⟩
    · exact (ne 2 0 (by decide) (hX.components_unique hAtom).1).elim
    · exact (ne 2 1 (by decide) (hX.components_unique hN).1).elim
    · have hEq : child=b := (hX.components_unique hB).2
      have hv' : RawRunValue R g child w := hEq.symm ▸ hv
      have head := (parser.2 (base+depth) x).2.2.1 child hX
      have oldMark : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+(depth+1)) (child+4) := by
        rw [← Nat.add_assoc]
        exact marked.below (by simp only [RawBank.Depends,head])
      obtain ⟨newTyped,newMark,read⟩ := small child w hv' (depth+1) oldTyped oldMark
      have newMark' : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+depth+1) (w+4) := by
        simpa only [Nat.add_assoc] using newMark
      refine ⟨.binderNode hY newTyped,RawBank.mark_actual_unary_wrapper true parser hY newMark',?_⟩
      intro t
      rw [OriginalPhysicalTrue.binder_exact H parser tags hn hb hnb hY newTyped J t,
        OriginalPhysicalTrue.binder_exact H parser tags hn hb hnb hX oldTyped I t]
      exact exists_congr (fun a=>read (Fin.snoc t a))
    · exact (ne 2 3 (by decide) (hX.components_unique hAll).1).elim
  | @allNode d root children hX oldTyped =>
    intro marked
    rcases step with ⟨_,_,_,_,_,_,hAtom,_,_,_,_⟩|⟨_,hN,_,_,_⟩|
      ⟨_,hB,_,_,_⟩|⟨⟨hAll,img⟩,hY⟩
    · exact (ne 3 0 (by decide) (hX.components_unique hAtom).1).elim
    · exact (ne 3 1 (by decide) (hX.components_unique hN).1).elim
    · exact (ne 3 2 (by decide) (hX.components_unique hB).1).elim
    · have hEq : children=c := (hX.components_unique hAll).2
      have fromChild (a : ℕ) (ha : R a children) : R a c := hEq ▸ ha
      have toChild (a : ℕ) (ha : R a c) : R a children := hEq.symm ▸ ha
      obtain ⟨head,childIndex⟩ := (parser.2 (base+depth) x).2.2.2.1 children hX
      have oldMark (a : ℕ) (ha : R a children) :
          B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+depth) (a+4) := by
        apply marked.below
        simp only [RawBank.Depends,head]
        exact ⟨a,by simp [childIndex a,show rawMem E a children from ha]⟩
      have through (z v : ℕ) (row : RawRunValue R g z v) :
          TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base depth v ∧
          B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+depth) (v+4) ∧
          ∀ t : Fin (base+depth)→D,
            OriginalPhysicalTrue (E:=E) nums base J depth v t ↔ OriginalPhysicalTrue (E:=E) nums base I depth z t := by
        have hz := toChild z (graph.argument_of_value row)
        exact small z v row depth (oldTyped z hz) (oldMark z hz)
      have newTyped (v : ℕ) (hv : R v w) :
          TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base depth v := by
        obtain ⟨z,hz⟩ := (img.exact v).mp hv
        exact (through z v hz).1
      have newMark (v : ℕ) (hv : R v w) :
          B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+depth) (v+4) := by
        obtain ⟨z,hz⟩ := (img.exact v).mp hv
        exact (through z v hz).2.1
      refine ⟨.allNode hY newTyped,RawBank.mark_actual_conjunction_root parser hY newMark,?_⟩
      intro t
      rw [OriginalPhysicalTrue.conjunction_exact H parser tags hn hb hnb hY newTyped J t,
        OriginalPhysicalTrue.conjunction_exact H parser tags hn hb hnb hX oldTyped I t]
      constructor
      · intro good z hz
        obtain ⟨v,hv⟩ := graph.2 z (fromChild z hz)
        exact ((through z v hv).2.2 t).mp (good v ((img.exact v).mpr ⟨z,hv⟩))
      · intro good v hv
        obtain ⟨z,hz⟩ := (img.exact v).mp hv
        exact ((through z v hz).2.2 t).mpr (good z (toChild z (graph.argument_of_value hz)))

include H ext parser tags hn hb hnb in
/-- Every accepted bounded fixed-five output has the intended
physical typed syntax and agrees on the literal identical tuple.
This does not depend on which actual run witnesses were collected. -/
theorem of_bounded_result (agreement : FixedLowerOriginalTapeAgreement nums I J)
    {x y packet : ℕ} (ac : Acc (rawMem E) x)
    (h : (DeltaFormula.rawRunResultF DeltaFormula.fixedLowerRewriteInstructionF).realize
      (rawMem E) ![omega,x,y,packet]) :
    FixedLowerTypedReadback E nums B base I J x y := by
  let R := rawMem E
  let q := DeltaFormula.fixedLowerRewriteInstructionF
  let down := DirectPhysicalChild R (nums 1) (nums 2) (nums 3)
  have dom x c g y w (hQ : q.realize R ![omega,x,c,g,y,w]) :
      ∀ z,R z c→down z x :=
    ((DeltaFormula.realize_fixedLowerRewriteInstructionF H ext x c g y w).mp hQ).dependencies
  have sound x c g y w (hQ : q.realize R ![omega,x,c,g,y,w])
      (dep : RawRunGraphOn R c g)
      (sm : ∀ z v,RawRunValue R g z v→FixedLowerTypedReadback E nums B base I J z v) :
      FixedLowerTypedReadback E nums B base I J x y :=
    local_sound H ext parser tags hn hb hnb agreement
      ((DeltaFormula.realize_fixedLowerRewriteInstructionF H ext x c g y w).mp hQ) dep sm
  obtain ⟨bank,rows,_,hC,hV⟩ := (DeltaFormula.realize_rawRunResultF R q omega x y packet).mp h
  exact actual_bounded_run_sound_of_accessible_keys R q omega down
    (FixedLowerTypedReadback E nums B base I J) dom sound
    (directPhysicalChild_acc_of_raw_acc (nums 1) (nums 2) (nums 3) ac) bank rows hC y hV

end FixedLowerTypedReadback

theorem fixedLower_address_tapes_agree {D : Type u} (nums : ℕ→ℕ) (inj : Injective nums)
    (I : RelationTape D) :
    FixedLowerOriginalTapeAgreement nums (addressEqualityTape nums (fun k l t=>I k (l+5) t))
      (addressEqualityTape nums I) :=
  fun k l t _=>fixedLowerAtom_tape_read nums inj I k l t

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.FixedLowerTypedReadback.of_bounded_result
#print axioms InvariantsUniversality.GregoryFragment.fixedLower_address_tapes_agree
