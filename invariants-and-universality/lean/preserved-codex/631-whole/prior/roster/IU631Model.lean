import IU631Language
open IU16410 IU823FO
open IU823 (U TransitiveZF RealM om)
open IU1082 (nat real)
open IU631 (C Q K X Tag QuotM q)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631FO
universe u
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}
namespace Presentation

variable (Z : TransitiveZF L)

def universeSets : Sets.{1} where
  obj := Carrier L
  mem := belongs
  empty := ⟨∅,Z.empty⟩
  pair a b := ⟨{a.val,b.val},Z.basic.upair a.property b.property⟩
  sUnion a := ⟨ZFSet.sUnion a.val,Z.basic.sUnion a.property⟩
  power a := ⟨(Z.base.power _ a.property).choose,(Z.base.power _ a.property).choose_spec.1⟩
  omega := ⟨om,Z.omega⟩
  -- Unconstrained symbols in IU823FO.Model. They are never used as cardinals or evaluation.
  omegaOne := ⟨∅,Z.empty⟩
  omegaTwo := ⟨∅,Z.empty⟩
  K := ⟨∅,Z.empty⟩
  app _ _ := ⟨∅,Z.empty⟩

def numeral (n : ℕ) : Carrier L := ⟨nat n,Z.natural n⟩
theorem zero : (universeSets Z).empty = numeral Z 0 := by
  apply Subtype.ext
  change (∅ : U) = nat 0
  simp [nat]

theorem succ (n) : (universeSets Z).succ (numeral Z n) = numeral Z (n+1) := by
  apply Subtype.ext
  change ZFSet.sUnion ({nat n,({nat n,nat n} : U)} : U) = nat (n+1)
  rw [show nat (n+1) = insert (nat n) (nat n) by simp [nat,Ordinal.toZFSet_add_one]]
  ext t
  rw [ZFSet.mem_sUnion,ZFSet.mem_insert_iff]
  constructor
  · rintro ⟨v,e,h⟩
    rcases ZFSet.mem_pair.mp e with rfl|rfl
    · exact .inr h
    · exact .inl ((ZFSet.mem_pair.mp h).elim id id)
  · rintro (h|h)
    · exact ⟨_,ZFSet.mem_pair.mpr (.inr rfl),ZFSet.mem_pair.mpr (.inl h)⟩
    · exact ⟨_,ZFSet.mem_pair.mpr (.inl rfl),h⟩

theorem memOmega (x : Carrier L) :
    (universeSets Z).mem x (universeSets Z).omega ↔ ∃ n, numeral Z n = x :=
  ZFSet.mem_range.trans (exists_congr fun _ => ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩)

def native : Model.{1} where
  toSets := universeSets Z
  ext a b e := by
    apply Subtype.ext
    ext t
    exact ⟨fun h => (e ⟨t,Z.transitive h a.property⟩).mp h,
      fun h => (e ⟨t,Z.transitive h b.property⟩).mpr h⟩
  empty_spec x := ZFSet.notMem_empty _
  pair_spec a b x := ZFSet.mem_pair.trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)
  union_spec a x := by
    apply ZFSet.mem_sUnion.trans
    constructor
    · rintro ⟨t,h,g⟩
      exact ⟨⟨t,Z.transitive h a.property⟩,h,g⟩
    · rintro ⟨y,h,g⟩
      exact ⟨y.val,h,g⟩
  power_spec a x := by
    apply ((Z.base.power _ a.property).choose_spec.2 x.val x.property).trans
    exact ⟨fun k y hy => k _ y.property hy,fun k y hy g => k ⟨y,hy⟩ g⟩
  infinity := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [zero]
      exact (memOmega Z _).mpr ⟨0,rfl⟩
    · intro x hx
      obtain ⟨n,rfl⟩ := (memOmega Z _).mp hx
      exact (memOmega Z _).mpr ⟨n+1,(succ Z n).symm⟩
    · intro a ha t ht
      obtain ⟨n,rfl⟩ := (memOmega Z _).mp ht
      clear ht
      induction n with
      | zero => rw [← zero]; exact ha.1
      | succ n ih => rw [← succ]; exact ha.2 _ ih
  foundation a ne := by
    obtain ⟨v,h,k⟩ := ZFSet.regularity a.val (fun e => ne (Subtype.ext e))
    refine ⟨⟨v,Z.transitive h a.property⟩,h,?_⟩
    intro x hx u
    have m : x.val ∈ a.val ∩ v := ZFSet.mem_inter.mpr ⟨u,hx⟩
    rw [k] at m
    exact ZFSet.notMem_empty _ m
  separation := separate Z
  replacement := replaceScheme Z

def identification : Iso (native Z) Z where
  e := Equiv.refl _
  mem _ _ := Iff.rfl

end Presentation
end IU631FO
