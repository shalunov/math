import IUGregoryActualAdmissibleNamedTupleComposition
import IUGregoryActualFiniteUniversalTrace
import IUGregoryActualFreshMappedAtom
import IUGregoryActualCanonicalFormulaRepresentatives

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def RawTypedMarkedAtom {D : Type u} (R : D→D→Prop)
    (omega zero two width root : D) : Prop :=
  ∃ label arity args,RawAtomFrame R root zero label arity args ∧ R arity omega ∧
    ((label=zero ∧ arity=two) ∨ (R label omega ∧ label≠zero)) ∧
    RawRunGraphOn R arity args ∧ RawRunFunctional R args ∧
    ∀ row,R row args→∃ x y,ModelsSetPair R row x y ∧ R y width

namespace DeltaFormula

def rawMarkedArgsWithinF {n : ℕ} (width args : Fin n) : DeltaFormula n :=
  bAll args (fun a row=>bindActualPair row (fun b _ y=>.mem y ((b ∘ a) width)))

theorem realize_rawMarkedArgsWithinF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (width args : Fin n) (t : Fin n→D) :
    (rawMarkedArgsWithinF width args).realize R t ↔
      ∀ row,R row (t args)→∃ x y,ModelsSetPair R row x y ∧ R y (t width) := by
  unfold rawMarkedArgsWithinF
  rw [realize_bAll]
  refine forall_congr' (fun row=>imp_congr_right (fun _=>?_ ))
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun _ y=>R y (t width)) ?_).trans ?_
  · intros
    simp only [DeltaFormula.realize,Fin.snoc_castSucc,Fin.snoc_last,Function.comp_apply]
  · simp only [Fin.snoc_last]

def rawTypedMarkedAtomF {n : ℕ} (omega zero two width root : Fin n) : DeltaFormula n :=
  bindRawAtomFrame root (fun a tag label arity args=>
    (DeltaFormula.equal tag (a zero)).and
      ((DeltaFormula.mem arity (a omega)).and
        ((((DeltaFormula.equal label (a zero)).and (.equal arity (a two))).bOr
          ((DeltaFormula.mem label (a omega)).and ((DeltaFormula.equal label (a zero)).neg))).and
          ((rawRunGraphOn arity args).and
            ((rawRunFunctionalF args).and (rawMarkedArgsWithinF (a width) args))))))

theorem realize_rawTypedMarkedAtomF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (om z two width root : Fin n) (t : Fin n→D) :
    (rawTypedMarkedAtomF om z two width root).realize R t ↔
      RawTypedMarkedAtom R (t om) (t z) (t two) (t width) (t root) := by
  unfold rawTypedMarkedAtomF bindRawAtomFrame RawTypedMarkedAtom RawAtomFrame
  let Q (label arity args : D) :=
    R arity (t om) ∧ ((label=t z ∧ arity=t two) ∨ (R label (t om) ∧ label≠t z)) ∧
      RawRunGraphOn R arity args ∧ RawRunFunctional R args ∧
        ∀ row,R row args→∃ x y,ModelsSetPair R row x y ∧ R y (t width)
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun tag front=>
    ∃ label mid arity args,ModelsSetPair R front label mid ∧ ModelsSetPair R mid arity args ∧
      tag=t z ∧ Q label arity args) ?_).trans ?_
  · intro s tag r front
    refine (realize_bindActualPair_of_exactRead R _ _ _ (fun label mid=>
      ∃ arity args,ModelsSetPair R mid arity args ∧ tag=t z ∧ Q label arity args) ?_).trans ?_
    · intro s' label r' mid
      refine (realize_bindActualPair_of_exactRead R _ _ _ (fun arity args=>tag=t z ∧ Q label arity args) ?_).trans ?_
      · intros
        simp only [Q,DeltaFormula.realize,realize_bOr,realize_rawRunGraphOn,realize_rawRunFunctionalF,
          realize_rawMarkedArgsWithinF,Fin.snoc_castSucc,Fin.snoc_last,Function.comp_apply]
      · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_last]
      constructor
      · rintro ⟨l,m,hM,k,g,hG,hT,hQ⟩
        exact ⟨l,m,k,g,hM,hG,hT,hQ⟩
      · rintro ⟨l,m,k,g,hM,hG,hT,hQ⟩
        exact ⟨l,m,hM,k,g,hG,hT,hQ⟩
  · constructor
    · rintro ⟨tag,front,hP,l,m,k,g,hM,hG,rfl,hQ⟩
      exact ⟨l,k,g,⟨front,m,hP,hM,hG⟩,hQ⟩
    · rintro ⟨l,k,g,⟨front,m,hP,hM,hG⟩,hQ⟩
      exact ⟨t z,front,hP,l,m,k,g,hM,hG,rfl,hQ⟩

end DeltaFormula

namespace OmegaStandard

theorem typed_marked_atom_is_actual {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega n k l p : ℕ}
    (H : OmegaStandard E nums omega) {args : Fin k→Fin n}
    (stamp : TypedRawAtomTape (E:=E) nums p (nums 0) l args)
    (label : RawBank.OriginalNumeralSymbol nums k l) :
    RawTypedMarkedAtom (rawMem E) omega (nums 0) (nums 2) (nums n) p := by
  obtain ⟨g,hA,hG⟩ := stamp
  refine ⟨l,nums k,g,hA,(H.2.2 _).mpr ⟨k,rfl⟩,?_ ,hG.runOn_numeral_arity H,
    hG.rawRunFunctional (fun i j e=>Fin.ext (H.nat_injective e)),?_⟩
  · rcases label with ⟨l',rfl⟩|⟨rfl,rfl⟩
    · exact Or.inr ⟨(H.2.2 _).mpr ⟨l'+1,rfl⟩,fun h=>(Nat.succ_ne_zero _ (H.nat_injective h)).elim⟩
    · exact Or.inl ⟨rfl,rfl⟩
  · intro row hr
    obtain ⟨i,hI⟩ := hG.2 row hr
    exact ⟨nums i,nums (args i),hI,H.member_nat_iff.mpr ⟨args i,(args i).isLt,rfl⟩⟩

theorem actual_typed_marked_atom_extract {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega n p : ℕ}
    (H : OmegaStandard E nums omega) (h : RawTypedMarkedAtom (rawMem E) omega (nums 0) (nums 2) (nums n) p) :
    ∃ (k l : ℕ) (args : Fin k→Fin n),TypedRawAtomTape (E:=E) nums p (nums 0) l args ∧
      RawBank.OriginalNumeralSymbol nums k l := by
  let R := rawMem E
  obtain ⟨l,rawArity,g,hFrame,hArity,hLabel,hCover,hUnique,hValues⟩ := h
  obtain ⟨k,rfl⟩ := (H.2.2 _).mp hArity
  have read (i : Fin k) : ∃ a : Fin n,RawRunValue R g (nums i) (nums a) := by
    obtain ⟨y,row,hr,hP⟩ := hCover.2 (nums i) (H.member_nat_iff.mpr ⟨i,i.isLt,rfl⟩)
    obtain ⟨a,b,hQ,hB⟩ := hValues row hr
    obtain ⟨rfl,rfl⟩ := hP.components_unique hQ
    obtain ⟨j,hj,rfl⟩ := H.member_nat_iff.mp hB
    exact ⟨⟨j,hj⟩,row,hr,hP⟩
  let arg (i : Fin k) := Classical.choose (read i)
  have actual (i : Fin k) : RawRunValue R g (nums i) (nums (arg i)) := Classical.choose_spec (read i)
  have hG : ModelsIndexGraph R (fun i : Fin k=>nums i) (fun i=>nums (arg i)) g := by
    refine ⟨actual,?_⟩
    intro row hr
    obtain ⟨x,y,hx,hP⟩ := hCover.1 row hr
    obtain ⟨i,hi,rfl⟩ := H.member_nat_iff.mp hx
    let j : Fin k := ⟨i,hi⟩
    have e : y=nums (arg j) := hUnique (nums i) y (nums (arg j)) ⟨row,hr,hP⟩ (actual j)
    rw [e] at hP
    exact ⟨j,hP⟩
  refine ⟨k,l,arg,⟨g,hFrame,hG⟩,?_⟩
  rcases hLabel with ⟨z,arity⟩|⟨atomLabel,nozero⟩
  · exact Or.inr ⟨z,H.nat_injective arity⟩
  · obtain ⟨j,rfl⟩ := (H.2.2 _).mp atomLabel
    cases j with
    | zero => exact (nozero rfl).elim
    | succ i => exact Or.inl ⟨i,rfl⟩

end OmegaStandard
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawTypedMarkedAtomF
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_typed_marked_atom_extract
