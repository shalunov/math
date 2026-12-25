import IUGregoryActualUpperSemanticReadbackCore
import IUGregoryActualUpperWholeFormation
import Lean.Elab.Tactic.Omega

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment
namespace ActualUpperTypedReadback

variable {D : Type u} {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary : ℕ}
variable (H : OmegaStandard E nums omega)
variable (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
variable (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
variable (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
variable (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
variable {I J : RelationTape D}
variable (idI : ∀ s : Fin 2→D,I 2 (nums 0) s ↔ s 0=s 1)
variable (idJ : ∀ s : Fin 2→D,J 2 (nums 0) s ↔ s 0=s 1)
variable (atoms : ActualUpperAtomAgreement nums I J)

include H ext parser tags hn hb hnb idI idJ atoms in
theorem local_sound {key c g y w : ℕ}
    (h : RawUpperKeyLocalInstruction (rawMem E) omega (nums 0) (nums 1) (nums 2) (nums 3) (nums 4)
      key c g y w) (cover : RawRunGraphOn (rawMem E) c g)
    (smaller : ∀ k v,RawRunValue (rawMem E) g k v→ActualUpperTypedReadback E nums B I J k v) :
    ActualUpperTypedReadback E nums B I J key y := by
  let R := rawMem E
  have ne (a b : ℕ) (h : a≠b) : nums a≠nums b := fun e=>h (H.nat_injective e)
  intro n p hKey typed mark
  obtain ⟨addr,width,key',branches⟩ := h
  obtain ⟨rfl,rfl⟩ := hKey.components_unique key'
  have atomTag
      (atomic : (y=p ∧ RawAtomFrame R p (nums 0) (nums 0) (nums 2) w) ∨
        (DeltaFormula.actualUpperOrdinaryAtomWitnessF 0 1 2 3 4 5 6 7 8 9).realize R
          (![omega,nums 0,nums 1,nums 2,nums 3,nums 4,nums n,p,y,w] : Fin 10→ℕ)) :
      ∃ a,ModelsSetPair R p (nums 0) a := by
    rcases atomic with ⟨_,⟨a,_,hA,_,_⟩⟩|hP
    · exact ⟨a,hA⟩
    · obtain ⟨_,_,_,a,_,hA,_,_⟩ := H.actual_upper_ordinary_input_positive ext hP
      exact ⟨a,hA⟩
  revert mark branches atomTag
  cases typed with
  | @atomNode _ p k l args stamp =>
    intro mk hStep _
    have label := mk.root ((parser.2 n p).1 k l args stamp)
    have hTag : ∃ v,ModelsSetPair R p (nums 0) v := by
      obtain ⟨_,⟨v,_,h,_,_⟩,_⟩ := stamp
      exact ⟨v,h⟩
    obtain ⟨_,hTag⟩ := hTag
    rcases hStep with ⟨empty,atomic⟩|neg|binder|all
    · rcases atomic with ⟨rfl,zeroFrame⟩|ordinary
      · have copy := stamp
        obtain ⟨_,source,_⟩ := copy
        obtain ⟨_,symbol,arity,_⟩ := source.fields_unique zeroFrame
        have eq : k=2 := H.nat_injective arity
        subst k
        subst l
        refine ⟨.atomNode stamp,mk,fun t=>?_⟩
        rw [OriginalPhysicalTrue.atom_exact H tags hn hb hnb stamp J t,
          OriginalPhysicalTrue.atom_exact H tags hn hb hnb stamp I t]
        exact (idJ (t ∘ args)).trans (idI (t ∘ args)).symm
      · rcases label with ⟨l',rfl⟩|⟨rfl,rfl⟩
        · obtain ⟨recv,rfl⟩ := H.actual_upper_ordinary_atom_witness_sound ext parser tags hn hb hnb stamp ordinary
          exact ⟨recv.typed,recv.marked,fun t=>(recv.truth D J idJ t).trans
            ((atoms n k l' args t).trans (OriginalPhysicalTrue.atom_exact H tags hn hb hnb stamp I t).symm)⟩
        · obtain ⟨l',j,a,hRaw⟩ := H.actual_upper_ordinary_input_positive ext ordinary
          obtain ⟨_,hSrc,_⟩ := stamp
          exact ((ne 0 (l'+1) ((by omega : 0≠l'+1))) (hSrc.fields_unique hRaw).2.1).elim
    · obtain ⟨_,_,_,hX,_⟩ := neg
      exact ((ne 0 1 (by decide)) (hTag.components_unique hX).1).elim
    · obtain ⟨_,_,_,hX,_⟩ := binder
      exact ((ne 0 2 (by decide)) (hTag.components_unique hX).1).elim
    · obtain ⟨_,hX,_⟩ := all
      exact ((ne 0 3 (by decide)) (hTag.components_unique hX).1).elim
  | @negNode _ p child hp oldTyped =>
    intro mk hStep atomHead
    rcases hStep with ⟨_,atomic⟩|neg|binder|all
    · obtain ⟨_,hX⟩ := atomHead atomic
      exact ((ne 1 0 (by decide)) (hp.components_unique hX).1).elim
    · obtain ⟨child',width',v,hX,hC,_,widthEq,hRow,hOut⟩ := neg
      obtain ⟨_,rfl⟩ := hp.components_unique hX
      subst width'
      have head := (parser.2 n p).2.1 child hp
      have mC := mk.below (m:=n) (j:=child+4) (by simp only [RawBank.Depends,head])
      obtain ⟨newTyped,newMark,read⟩ := smaller w v hRow n child hC oldTyped mC
      refine ⟨.negNode hOut newTyped,RawBank.mark_actual_unary_wrapper false parser hOut newMark,fun t=>?_⟩
      rw [OriginalPhysicalTrue.neg_exact H parser tags hn hb hnb hOut newTyped J t,
        OriginalPhysicalTrue.neg_exact H parser tags hn hb hnb hp oldTyped I t]
      exact not_congr (read t)
    · obtain ⟨_,_,_,hX,_⟩ := binder
      exact ((ne 1 2 (by decide)) (hp.components_unique hX).1).elim
    · obtain ⟨_,hX,_⟩ := all
      exact ((ne 1 3 (by decide)) (hp.components_unique hX).1).elim
  | @binderNode _ p child hp oldTyped =>
    intro mk hStep atomHead
    rcases hStep with ⟨_,atomic⟩|neg|binder|all
    · obtain ⟨_,hX⟩ := atomHead atomic
      exact ((ne 2 0 (by decide)) (hp.components_unique hX).1).elim
    · obtain ⟨_,_,_,hX,_⟩ := neg
      exact ((ne 2 1 (by decide)) (hp.components_unique hX).1).elim
    · obtain ⟨child',width',v,hX,hC,_,hWidth,hRun,hOut⟩ := binder
      obtain ⟨_,rfl⟩ := hp.components_unique hX
      have eq : width'=nums (n+1) := ext _ _ (fun z=>(hWidth.2 z).trans (H.2.1 n z).symm)
      subst width'
      have head := (parser.2 n p).2.2.1 child hp
      have mC := mk.below (m:=n+1) (j:=child+4) (by simp only [RawBank.Depends,head])
      have oldZero : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) (n+1) 0 child :=
        oldTyped.rebase_total_width rfl
      obtain ⟨newZero,newMark,read⟩ := smaller w v hRun (n+1) child hC oldZero mC
      have newOne := newZero.as_existential_body
      refine ⟨.binderNode hOut newOne,RawBank.mark_actual_unary_wrapper true parser hOut newMark,fun t=>?_⟩
      rw [OriginalPhysicalTrue.binder_exact H parser tags hn hb hnb hOut newOne J t,
        OriginalPhysicalTrue.binder_exact H parser tags hn hb hnb hp oldTyped I t]
      refine exists_congr (fun a=>?_ )
      let s : Fin (n+1) → D := Fin.snoc t a
      exact (typed_depth_one_true_iff_depth_zero H parser tags hn hb hnb newOne newZero J s).trans
        ((read s).trans (typed_depth_one_true_iff_depth_zero H parser tags hn hb hnb oldTyped oldZero I s).symm)
    · obtain ⟨_,hX,_⟩ := all
      exact ((ne 2 3 (by decide)) (hp.components_unique hX).1).elim
  | @allNode _ p roster hp oldTyped =>
    intro mk hStep atomHead
    rcases hStep with ⟨_,atomic⟩|neg|binder|all
    · obtain ⟨_,hX⟩ := atomHead atomic
      exact ((ne 3 0 (by decide)) (hp.components_unique hX).1).elim
    · obtain ⟨_,_,_,hX,_⟩ := neg
      exact ((ne 3 1 (by decide)) (hp.components_unique hX).1).elim
    · obtain ⟨_,_,_,hX,_⟩ := binder
      exact ((ne 3 2 (by decide)) (hp.components_unique hX).1).elim
    · obtain ⟨roster',hX,keys,image,hOut⟩ := all
      obtain ⟨_,rfl⟩ := hp.components_unique hX
      obtain ⟨head,childIndex⟩ := (parser.2 n p).2.2.2.1 roster hp
      have oldMark (a : ℕ) (ha : R a roster) :
          B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (a+4) := by
        apply mk.below
        simp only [RawBank.Depends,head]
        exact ⟨a,by simp [childIndex a,show rawMem E a roster from ha]⟩
      have one (k v a : ℕ) (hv : RawRunValue R g k v) (ha : R a roster)
          (hK : ModelsSetPair R k a (nums n)) :=
        smaller k v hv n a hK (oldTyped a ha) (oldMark a ha)
      have back (v : ℕ) (hv : R v w) :
          ∃ a,R a roster ∧
            TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 v ∧
            B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (v+4) ∧
            ∀ t : Fin n→D,OriginalPhysicalTrue (E:=E) nums n J 0 v t ↔ OriginalPhysicalTrue (E:=E) nums n I 0 a t := by
        obtain ⟨k,hk⟩ := (image.exact v).mp hv
        obtain ⟨a,ha,hK⟩ := keys.1 k (cover.argument_of_value hk)
        exact ⟨a,ha,one k v a hk ha hK⟩
      have typedOut (v : ℕ) (hv : R v w) :
          TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 v := by
        obtain ⟨_,_,hT,_,_⟩ := back v hv
        exact hT
      have markOut (v : ℕ) (hv : R v w) :
          B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (v+4) := by
        obtain ⟨_,_,_,hM,_⟩ := back v hv
        exact hM
      refine ⟨.allNode hOut typedOut,RawBank.mark_actual_conjunction_root parser hOut markOut,fun t=>?_⟩
      rw [OriginalPhysicalTrue.conjunction_exact H parser tags hn hb hnb hOut typedOut J t,
        OriginalPhysicalTrue.conjunction_exact H parser tags hn hb hnb hp oldTyped I t]
      constructor
      · intro good a ha
        obtain ⟨k,hk,hK⟩ := keys.2 a ha
        obtain ⟨v,row⟩ := cover.2 k hk
        exact ((one k v a row ha hK).2.2 t).mp (good v ((image.exact v).mpr ⟨k,row⟩))
      · intro good v hv
        obtain ⟨a,ha,_,_,read⟩ := back v hv
        exact (read t).mpr (good a ha)

end ActualUpperTypedReadback
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.ActualUpperTypedReadback.local_sound
