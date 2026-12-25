import IUGregoryActualDirectFalseTapeLocalSound
import IUGregoryActualNativeTypedMarkCore

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

theorem RawRunGraphOn.actual_boolean_fold_exists {D : Type u} {R : D→D→Prop}
    {domain graph zero one : D} (g : RawRunGraphOn R domain graph)
    (binary : ∀ k b,RawRunValue R graph k b→b=zero ∨ b=one) (useAll : Bool) :
    ∃ out,RawRunBooleanFold R useAll domain graph zero one out := by
  cases useAll with
  | false =>
    by_cases h : RawRunSomeValue R domain graph one
    · exact ⟨one,Or.inl ⟨rfl,h⟩⟩
    · refine ⟨zero,Or.inr ⟨rfl,?_⟩⟩
      intro k hk
      obtain ⟨b,hr⟩ := g.2 k hk
      rcases binary k b hr with e|e
      · exact e ▸ hr
      · exact (h ⟨k,hk,e ▸ hr⟩).elim
  | true =>
    by_cases h : RawRunAllValue R domain graph one
    · exact ⟨one,Or.inl ⟨rfl,h⟩⟩
    · refine ⟨zero,Or.inr ⟨rfl,?_⟩⟩
      by_contra no
      apply h
      intro k hk
      obtain ⟨b,hr⟩ := g.2 k hk
      rcases binary k b hr with e|e
      · exact (no ⟨k,hk,e ▸ hr⟩).elim
      · exact e ▸ hr

def TypedFalseTapeKey (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) (B : RawBank)
    (base key : ℕ) : Prop :=
  ∃ (d root pack env : ℕ) (t : Fin (base+d)→ℕ),
    ModelsSetPair (rawMem E) key root pack ∧ ModelsSetPair (rawMem E) pack (nums (base+d)) env ∧
    TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base d root ∧
    B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+d) (root+4) ∧
    ActualCodeValuation (E:=E) nums t env

structure RawFalseTapeChildWork (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) (B : RawBank)
    (omega base key dom : ℕ) : Prop where
  below_good : ∀ k,rawMem E k dom→
    RawValuationKeyBelow (rawMem E) (nums 1) (nums 2) (nums 3) k key ∧ TypedFalseTapeKey E nums B base k
  step : ∀ g,RawRunGraphOn (rawMem E) dom g→
    (∀ k b,RawRunValue (rawMem E) g k b→b=nums 0 ∨ b=nums 1)→
    ∃ out,RawFalseTapeLocalCheck (rawMem E) omega (nums 0) (nums 1) (nums 2) (nums 3) key dom g out

namespace TypedFalseTapeKey

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega base : ℕ}
variable (H : OmegaStandard E nums omega)
variable (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
variable (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
variable (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
variable (ins : HasInternalInsert (rawMem E))
variable (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
variable (union : HasInternalUnion (rawMem E))

include H ext parser pair ins coll sep union in
theorem actual_child_work {key : ℕ} (good : TypedFalseTapeKey E nums B base key) :
    ∃ dom,RawFalseTapeChildWork E nums B omega base key dom := by
  let R := rawMem E
  have empty (a : ℕ) : ¬R a (nums 0) := fun a0=>Bool.false_ne_true ((H.1 a).symm.trans a0)
  obtain ⟨d,p,pack,env,t,hKey,hEnv,typed,marked,val⟩ := good
  revert marked t val hEnv hKey
  cases typed with
  | @atomNode d p k label args stamp =>
    intro t hKey hEnv mark val
    have oldLabel := mark.root ((parser.2 (base+d) p).1 k label args stamp)
    obtain ⟨out,read⟩ := H.false_tape_atomic_read_exists t stamp oldLabel val.2
    exact ⟨nums 0,⟨fun k hk=>(empty k hk).elim,fun _ _ _=>
      ⟨out,(RawFalseTapeLocalCheck.at_key hKey hEnv).mpr (Or.inl ⟨empty,read⟩)⟩⟩⟩
  | @negNode d p child hp childTyped =>
    intro t hKey hEnv mark val
    have head := (parser.2 (base+d) p).2.1 child hp
    have childMark := mark.below (m:=base+d) (j:=child+4) (by simp only [RawBank.Depends,head])
    obtain ⟨entry,hEntry⟩ := pair child pack
    obtain ⟨dom,hDom⟩ := ins entry (nums 0)
    have entryExact (k : ℕ) : R k dom ↔ k=entry := by
      unfold R; rw [hDom k]
      exact ⟨fun h=>h.elim id (fun h=>(empty k h).elim),Or.inl⟩
    have parent : RawValuationKey R key p (nums (base+d)) env := ⟨pack,hKey,hEnv⟩
    have keys : RawNegAssignmentKeyBank R child pack dom :=
      ⟨fun k hk=>(entryExact k).mp hk ▸ hEntry,⟨entry,(entryExact entry).mpr rfl⟩⟩
    refine ⟨dom,⟨?_,?_⟩⟩
    · intro k hk
      have hE := keys.1 k hk
      exact ⟨⟨p,nums (base+d),env,child,nums (base+d),env,parent,⟨pack,hE,hEnv⟩,Or.inl hp⟩,
        ⟨d,child,pack,env,t,hE,hEnv,childTyped,childMark,val⟩⟩
    · intro g over binary
      obtain ⟨b,hr⟩ := over.2 entry ((entryExact entry).mpr rfl)
      have oneRow (bit : ℕ) (eq : b=bit) : RawRunSomeValue R dom g bit :=
        ⟨entry,(entryExact entry).mpr rfl,eq ▸ hr⟩
      obtain ⟨out,flip⟩ : ∃ y,RawFalseTapeFlip R dom g (nums 0) (nums 1) y := by
        rcases binary entry b hr with e|e
        · exact ⟨nums 1,Or.inl ⟨rfl,oneRow _ e⟩⟩
        · exact ⟨nums 0,Or.inr ⟨rfl,oneRow _ e⟩⟩
      exact ⟨out,(RawFalseTapeLocalCheck.at_key hKey hEnv).mpr
        (Or.inr ⟨nums 1,child,hp,Or.inl ⟨rfl,keys,flip⟩⟩)⟩
  | @binderNode d p child hp childTyped =>
    intro t hKey hEnv mark val
    let n := base+d
    have head := (parser.2 (base+d) p).2.2.1 child hp
    have childMark : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+(d+1)) (child+4) := by
      rw [← Nat.add_assoc]
      exact mark.below (by simp only [RawBank.Depends,head])
    obtain ⟨dom,only,each⟩ := actual_valuation_extension_keys pair ins coll sep union
      child (nums n) (nums (n+1)) env (nums (n+1))
    have keys : RawExtendedAssignmentKeyBank R child (nums n) (nums (n+1)) env dom := ⟨only,each⟩
    have parent : RawValuationKey R key p (nums n) env := ⟨pack,hKey,hEnv⟩
    refine ⟨dom,⟨?_,?_⟩⟩
    · intro k hk
      obtain ⟨v,e,hv,hLoc,hSnoc⟩ := keys.1 k hk
      obtain ⟨i,hi,rfl⟩ := H.member_nat_iff.mp hv
      have val' := val.extend hi hSnoc
      obtain ⟨pack',first,second⟩ := hLoc
      refine ⟨⟨p,nums n,env,child,nums (n+1),e,parent,⟨pack',first,second⟩,Or.inr (Or.inl hp)⟩,
        ⟨d+1,child,pack',e,Fin.snoc t i,first,?_,childTyped,childMark,?_⟩⟩
      · simpa only [n,Nat.add_assoc] using second
      · simpa only [n,Nat.add_assoc] using val'
    · intro g over binary
      obtain ⟨out,fold⟩ := over.actual_boolean_fold_exists binary false
      have next : R (nums (n+1)) omega := (H.2.2 _).mpr ⟨n+1,rfl⟩
      exact ⟨out,(RawFalseTapeLocalCheck.at_key hKey hEnv).mpr (Or.inr
        ⟨nums 2,child,hp,Or.inr (Or.inl ⟨rfl,nums (n+1),next,H.2.1 n,keys,fold⟩)⟩)⟩
  | @allNode d p roster hp childTyped =>
    intro t hKey hEnv mark val
    obtain ⟨head,childIndex⟩ := (parser.2 (base+d) p).2.2.2.1 roster hp
    have childMark (a : ℕ) (ha : R a roster) :
        B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+d) (a+4) := by
      apply mark.below
      simp only [RawBank.Depends,head]
      exact ⟨a,by simp [childIndex a,show rawMem E a roster from ha]⟩
    obtain ⟨dom,exactDom⟩ := actual_pair_fixed_second_image R ext pair coll sep roster pack
    have keys : RawSameAssignmentKeyBank R roster pack dom := by
      refine ⟨fun k=>(exactDom k).mp,fun a ha=>?_⟩
      obtain ⟨k,hK⟩ := pair a pack
      exact ⟨k,(exactDom k).mpr ⟨a,ha,hK⟩,hK⟩
    have parent : RawValuationKey R key p (nums (base+d)) env := ⟨pack,hKey,hEnv⟩
    refine ⟨dom,⟨?_,?_⟩⟩
    · intro k hk
      obtain ⟨a,ha,hC⟩ := keys.1 k hk
      exact ⟨⟨p,nums (base+d),env,a,nums (base+d),env,parent,⟨pack,hC,hEnv⟩,
        Or.inr (Or.inr ⟨roster,hp,ha⟩)⟩,⟨d,a,pack,env,t,hC,hEnv,childTyped a ha,childMark a ha,val⟩⟩
    · intro g over binary
      obtain ⟨out,fold⟩ := over.actual_boolean_fold_exists binary true
      exact ⟨out,(RawFalseTapeLocalCheck.at_key hKey hEnv).mpr
        (Or.inr ⟨nums 3,roster,hp,Or.inr (Or.inr ⟨rfl,keys,fold⟩)⟩)⟩

end TypedFalseTapeKey
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.TypedFalseTapeKey.actual_child_work
