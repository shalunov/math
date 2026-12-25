import IUGregoryActualDirectFalseTapeDispatch
import IUGregoryActualBoundedRunLocalShape

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

theorem RawRunGraphOn.actual_boolean_fold_true {D : Type u} {R : D→D→Prop}
    {domain graph zero one out : D} (g : RawRunGraphOn R domain graph)
    (ne : zero≠one) (truth : D→Prop)
    (read : ∀ k b,RawRunValue R graph k b→(b=zero ∨ b=one) ∧ (b=one ↔ truth k))
    {useAll : Bool} (fold : RawRunBooleanFold R useAll domain graph zero one out) :
    out=one ↔ if useAll then (∀ k,R k domain→truth k) else (∃ k,R k domain ∧ truth k) := by
  have h := (g.actual_boolean_fold ne truth read useAll).mp fold
  cases useAll
  · rcases h with ⟨e,yes⟩|⟨e,no⟩
    · exact ⟨fun _=>yes,fun _=>e⟩
    · exact ⟨fun h=>(ne (e.symm.trans h)).elim,fun h=>(no h).elim⟩
  · rcases h with ⟨e,yes⟩|⟨e,no⟩
    · exact ⟨fun _=>yes,fun _=>e⟩
    · exact ⟨fun h=>(ne (e.symm.trans h)).elim,fun h=>(no h).elim⟩

/-- The certificate is interpreted at a given physical root and
its exact finite typed assignment. Different valid arities for a
reused raw root remain different input keys. -/
def TypedFalseTapeVerdict (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) (B : RawBank)
    (base key out : ℕ) : Prop :=
  ∀ d p pack env (t : Fin (base+d)→ℕ),
    ModelsSetPair (rawMem E) key p pack→ModelsSetPair (rawMem E) pack (nums (base+d)) env→
    TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base d p→
    B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+d) (p+4)→
    ActualCodeValuation (E:=E) nums t env→
    (out=nums 0 ∨ out=nums 1) ∧
      (out=nums 1 ↔ OriginalPhysicalTrue (E:=E) nums base (ActualFalsePhysicalTape nums) d p t)

namespace TypedFalseTapeVerdict

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary base : ℕ}
variable (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends)
variable (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
variable (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
variable (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
variable (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)

include H wf ext parser tags hn hb hnb in
theorem local_sound {key c g out : ℕ}
    (step : RawFalseTapeLocalCheck (rawMem E) omega (nums 0) (nums 1) (nums 2) (nums 3) key c g out)
    (over : RawRunGraphOn (rawMem E) c g)
    (small : ∀ k v,RawRunValue (rawMem E) g k v→TypedFalseTapeVerdict E nums B base k v) :
    TypedFalseTapeVerdict E nums B base key out := by
  let R := rawMem E
  let I := ActualFalsePhysicalTape nums
  have ne (a b : ℕ) (h : a≠b) : nums a≠nums b := fun eq=>h (H.nat_injective eq)
  intro d p pack env t hKey hEnv typed marked tt
  have single := (RawFalseTapeLocalCheck.at_key hKey hEnv).mp step
  refine ⟨step.range,?_⟩
  revert marked t tt hEnv hKey single
  cases typed with
  | @atomNode d p k l args stamp =>
    intro t _ _ mark val node
    have oldMark := mark.root ((parser.2 (base+d) p).1 k l args stamp)
    have hp : ∃ x,ModelsSetPair R p (nums 0) x := by
      obtain ⟨_,⟨fr,_,h,_,_⟩,_⟩ := stamp
      exact ⟨fr,h⟩
    obtain ⟨_,hp⟩ := hp
    exact (H.false_tape_atomic_read_sound tags hn hb hnb t stamp oldMark val.2
      (node.at_atom hp (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 0 3 (by decide)))).2
  | @negNode d p child hp oldTyped =>
    intro t _ hEnv mark val node
    obtain ⟨keys,flip⟩ := node.at_neg hp (ne 1 0 (by decide)) (ne 1 2 (by decide)) (ne 1 3 (by decide))
    have head := (parser.2 (base+d) p).2.1 child hp
    have oldMark := mark.below (m:=base+d) (j:=child+4) (by simp only [RawBank.Depends,head])
    have read (k b : ℕ) (row : RawRunValue R g k b) :=
      small k b row d child pack env t (keys.1 k (over.argument_of_value row)) hEnv oldTyped oldMark val
    obtain ⟨yes,no⟩ := over.actual_boolean_contents (ne 0 1 (by decide))
      (fun _=>OriginalPhysicalTrue (E:=E) nums base I d child t) read
    rw [OriginalPhysicalTrue.neg_exact H parser tags hn hb hnb hp oldTyped I t]
    rcases flip with ⟨e,k,hk,row⟩|⟨e,k,hk,row⟩
    · exact ⟨fun _=>(no k hk).mp row,fun _=>e⟩
    · exact ⟨fun same=>(ne 0 1 (by decide) (e.symm.trans same)).elim,
        fun falseHere=>(falseHere ((yes k hk).mp row)).elim⟩
  | @binderNode d p child hp oldTyped =>
    intro t _ hEnv mark val node
    obtain ⟨next,_,succ,keys,fold⟩ :=
      node.at_binder hp (ne 2 0 (by decide)) (ne 2 1 (by decide)) (ne 2 3 (by decide))
    have eq : next=nums (base+d+1) := ext _ _ (fun x=>(succ x).trans (H.2.1 (base+d) x).symm)
    subst next
    have head := (parser.2 (base+d) p).2.2.1 child hp
    have oldMark : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+(d+1)) (child+4) := by
      rw [← Nat.add_assoc]
      exact mark.below (by simp only [RawBank.Depends,head])
    let Q (k : ℕ) := ∃ v env',v<base+d+1 ∧
      RawValuationKey R k child (nums (base+d+1)) env' ∧
      RawTupleSnoc R env (nums (base+d)) (nums v) env' ∧
      OriginalPhysicalTrue (E:=E) nums base I (d+1) child (Fin.snoc t v)
    have readAt (k b v env' : ℕ) (row : RawRunValue R g k b) (hv : v<base+d+1)
        (entry : RawValuationKey R k child (nums (base+d+1)) env')
        (snoc : RawTupleSnoc R env (nums (base+d)) (nums v) env') :
        (b=nums 0 ∨ b=nums 1) ∧
          (b=nums 1 ↔ OriginalPhysicalTrue (E:=E) nums base I (d+1) child (Fin.snoc t v)) := by
      obtain ⟨pk,first,second⟩ := entry
      exact small k b row (d+1) child pk env' (Fin.snoc t v)
        first (by simpa only [Nat.add_assoc] using second) oldTyped oldMark
        (by simpa only [Nat.add_assoc] using val.extend hv snoc)
    have read (k b : ℕ) (row : RawRunValue R g k b) :
        (b=nums 0 ∨ b=nums 1) ∧ (b=nums 1 ↔ Q k) := by
      obtain ⟨v,env',inside,loc,snoc⟩ := keys.1 k (over.argument_of_value row)
      obtain ⟨i,hi,rfl⟩ := H.member_nat_iff.mp inside
      have here := readAt k b i env' row hi loc snoc
      refine ⟨here.1,fun yes=>⟨i,env',hi,loc,snoc,here.2.mp yes⟩,?_⟩
      rintro ⟨i',e',hi',lo',hs',trueRead⟩
      exact (readAt k b i' e' row hi' lo' hs').2.mpr trueRead
    refine (over.actual_boolean_fold_true (ne 0 1 (by decide)) Q read fold).trans ?_
    refine Iff.trans ?_ (B.actual_false_tape_binder_finite_profile H wf parser tags hn hb hnb
      hp oldTyped oldMark t val.1).symm
    constructor
    · rintro ⟨k,_,v,env',hv,_,_,trueRead⟩
      exact ⟨v,hv,trueRead⟩
    · rintro ⟨v,hv,trueRead⟩
      obtain ⟨k,env',hk,loc,snoc⟩ := keys.2 (nums v) (H.member_nat_iff.mpr ⟨v,hv,rfl⟩)
      exact ⟨k,hk,v,env',hv,loc,snoc,trueRead⟩
  | @allNode d p roster hp oldTyped =>
    intro t _ hEnv mark val node
    obtain ⟨keys,fold⟩ := node.at_all hp (ne 3 0 (by decide)) (ne 3 1 (by decide)) (ne 3 2 (by decide))
    obtain ⟨head,childIndex⟩ := (parser.2 (base+d) p).2.2.2.1 roster hp
    have oldMark (a : ℕ) (ha : R a roster) :
        B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+d) (a+4) := by
      apply mark.below
      simp only [RawBank.Depends,head]
      exact ⟨a,by simp [childIndex a,show rawMem E a roster from ha]⟩
    let Q (k : ℕ) := ∃ a,R a roster ∧ ModelsSetPair R k a pack ∧
      OriginalPhysicalTrue (E:=E) nums base I d a t
    have readAt (k b a : ℕ) (row : RawRunValue R g k b) (ha : R a roster)
        (entry : ModelsSetPair R k a pack) :=
      small k b row d a pack env t entry hEnv (oldTyped a ha) (oldMark a ha) val
    have read (k b : ℕ) (row : RawRunValue R g k b) :
        (b=nums 0 ∨ b=nums 1) ∧ (b=nums 1 ↔ Q k) := by
      obtain ⟨a,ha,hK⟩ := keys.1 k (over.argument_of_value row)
      have h := readAt k b a row ha hK
      refine ⟨h.1,fun yes=>⟨a,ha,hK,h.2.mp yes⟩,?_⟩
      rintro ⟨a',ha',hK',hTr⟩
      exact (readAt k b a' row ha' hK').2.mpr hTr
    refine (over.actual_boolean_fold_true (ne 0 1 (by decide)) Q read fold).trans ?_
    rw [OriginalPhysicalTrue.conjunction_exact H parser tags hn hb hnb hp oldTyped I t]
    constructor
    · intro yes a ha
      obtain ⟨k,hk,haK⟩ := keys.2 a ha
      obtain ⟨a',_,haK',read⟩ := yes k hk
      exact (haK.components_unique haK').1.symm ▸ read
    · intro yes k hk
      obtain ⟨a,ha,haK⟩ := keys.1 k hk
      exact ⟨a,ha,haK,yes a ha⟩

end TypedFalseTapeVerdict
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.TypedFalseTapeVerdict.local_sound
