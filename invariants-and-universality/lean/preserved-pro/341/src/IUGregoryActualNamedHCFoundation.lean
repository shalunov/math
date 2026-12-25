import Mathlib.SetTheory.ZFC.Rank
import Mathlib.Data.Set.Countable
import Mathlib.Basic.Countable.Small
import Mathlib.Basic.Denumerable
import Lean.Elab.Tactic.Omega

open Set Function
open scoped Classical
universe u v

namespace InvariantsUniversality.GregoryFragment

/-- The actual hereditary countability predicate on physical
ZFC sets, not merely external countability of the carrier.
The entire carrier need not be countable. -/
def ZFHereditaryCountable (x : ZFSet.{u}) : Prop :=
  x.Hereditarily (fun y=> (y : Set ZFSet.{u}).Countable)

abbrev HCUniverse := {x : ZFSet.{u} // ZFHereditaryCountable x}

def hcMem (a b : HCUniverse.{u}) : Prop := a.val ∈ b.val

namespace ZFHereditaryCountable

theorem countable {a : ZFSet.{u}} (h : ZFHereditaryCountable a) : (a : Set ZFSet.{u}).Countable :=
  h.self

theorem child {a b : ZFSet.{u}} (h : ZFHereditaryCountable a) (hb : b∈a) :
    ZFHereditaryCountable b := h.mem hb

theorem intro_members {a : ZFSet.{u}} (h : (a : Set ZFSet.{u}).Countable)
    (hy : ∀ y ∈ a, ZFHereditaryCountable y) : ZFHereditaryCountable a :=
  ZFSet.hereditarily_iff.mpr ⟨h,hy⟩

theorem subset {a b : ZFSet.{u}} (h : ZFHereditaryCountable b) (hab : a⊆b) :
    ZFHereditaryCountable a :=
  intro_members (h.countable.mono (ZFSet.coe_subset_coe.mpr hab)) (fun _ hy=>h.child (hab hy))

theorem empty : ZFHereditaryCountable (∅ : ZFSet.{u}) := by
  apply intro_members
  · simp
  · simp

theorem insert {a b : ZFSet.{u}} (ha : ZFHereditaryCountable a)
    (hb : ZFHereditaryCountable b) : ZFHereditaryCountable (insert a b) := by
  apply intro_members
  · rw [ZFSet.coe_insert]
    exact hb.countable.insert a
  · intro y hY
    rcases ZFSet.mem_insert_iff.mp hY with rfl|h
    · exact ha
    · exact hb.child h

theorem pair {a b : ZFSet.{u}} (ha : ZFHereditaryCountable a)
    (hb : ZFHereditaryCountable b) : ZFHereditaryCountable (ZFSet.pair a b) := by
  unfold ZFSet.pair
  exact insert (insert ha empty) (insert (insert ha (insert hb empty)) empty)

theorem range {I : Type v} [Countable I] (f : I→ZFSet.{u})
    (h : ∀ i, ZFHereditaryCountable (f i)) : ZFHereditaryCountable (ZFSet.range f) := by
  apply intro_members
  · rw [ZFSet.coe_range]
    exact Set.countable_range f
  · intro a ha
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp ha
    exact h i

theorem union {a : ZFSet.{u}} (h : ZFHereditaryCountable a) :
    ZFHereditaryCountable (ZFSet.sUnion a) := by
  apply intro_members
  · have : Countable (a : Set ZFSet.{u}) := h.countable
    have e : (ZFSet.sUnion a : Set ZFSet.{u}) =
        ⋃ z : (a : Set ZFSet.{u}), (z.val : Set ZFSet.{u}) := by
      ext y
      constructor
      · intro hy
        obtain ⟨z,hz,hY⟩ := ZFSet.mem_sUnion.mp hy
        exact Set.mem_iUnion.mpr ⟨⟨z,hz⟩,hY⟩
      · intro hy
        obtain ⟨z,hY⟩ := Set.mem_iUnion.mp hy
        exact ZFSet.mem_sUnion.mpr ⟨z,z.property,hY⟩
    rw [e]
    exact Set.countable_iUnion (fun z=>(h.child z.property).countable)
  · intro y hy
    obtain ⟨z,hz,hy⟩ := ZFSet.mem_sUnion.mp hy
    exact (h.child hz).child hy

end ZFHereditaryCountable

namespace HCUniverse

theorem extensional (x y : HCUniverse.{u}) (h : ∀ a, hcMem a x ↔ hcMem a y) : x=y := by
  apply Subtype.ext
  ext a
  constructor
  · intro hx
    exact (h ⟨a,x.property.child hx⟩).mp hx
  · intro hy
    exact (h ⟨a,y.property.child hy⟩).mpr hy

theorem separation (S : HCUniverse.{u}) (P : HCUniverse.{u}→Prop) :
    ∃ B, ∀ a, hcMem a B ↔ hcMem a S ∧ P a := by
  let A := ZFSet.sep (fun x=> ∃ hx : ZFHereditaryCountable x, P ⟨x,hx⟩) S.val
  have sub : A⊆S.val := fun _ h=>(ZFSet.mem_sep.mp h).1
  refine ⟨⟨A,S.property.subset sub⟩,fun a=>?_⟩
  change a.val ∈ A ↔ a.val ∈ S.val ∧ P a
  rw [ZFSet.mem_sep]
  exact and_congr_right' ⟨fun ⟨h,P'⟩ => by simpa using P',fun hp=>⟨a.property,hp⟩⟩

/-- Actual internal witness set in the hereditary-countable
universe. This is full external collection for predicates
over this structure and in particular yields every Delta0
instance, without power set or assuming an elementary model. -/
theorem collection (S : HCUniverse.{u}) (P : HCUniverse.{u}→HCUniverse.{u}→Prop)
    (h : ∀ x, hcMem x S → ∃ y, P x y) :
    ∃ B, ∀ x, hcMem x S → ∃ y, hcMem y B ∧ P x y := by
  let I := (S.val : Set ZFSet.{u})
  let _ : Countable I := S.property.countable
  let input (x : I) : HCUniverse.{u} := ⟨x.val,S.property.child x.property⟩
  have localWitness (x : I) := h (input x) x.property
  choose f hf using localWitness
  let B := ZFSet.range (fun x=> (f x).val)
  have hB := ZFHereditaryCountable.range (fun x=> (f x).val) (fun x=>(f x).property)
  refine ⟨⟨B,hB⟩,fun x hx=>?_⟩
  let i : I := ⟨x.val,hx⟩
  exact ⟨f i,ZFSet.mem_range_self (f:=fun x=>(f x).val) i,hf i⟩

/-- Choice graph in the *same* physical hereditary-countable
carrier. No external function is taken as an implicit set.
For each actual nonempty member of S the graph contains
exactly one ordered pair with a second coordinate in that
member. -/
theorem choice (S : HCUniverse.{u})
    (h : ∀ x, hcMem x S → ∃ y, hcMem y x) :
    ∃ g : HCUniverse.{u}, ∀ x, hcMem x S →
      ∃! y : HCUniverse.{u}, hcMem y x ∧ ZFSet.pair x.val y.val ∈ g.val := by
  let I := (S.val : Set ZFSet.{u})
  let _ : Countable I := S.property.countable
  let input (x : I) : HCUniverse.{u} := ⟨x.val,S.property.child x.property⟩
  have localWitness (x : I) := h (input x) x.property
  choose f hf using localWitness
  let F (x : I) := ZFSet.pair x.val (f x).val
  have hG := ZFHereditaryCountable.range F (fun x=>
    ZFHereditaryCountable.pair (S.property.child x.property) (f x).property)
  refine ⟨⟨ZFSet.range F,hG⟩,fun x hx=>?_⟩
  let i : I := ⟨x.val,hx⟩
  refine ⟨f i,⟨hf i,ZFSet.mem_range_self (f:=F) i⟩,fun y hy=>?_⟩
  obtain ⟨j,hJ⟩ := ZFSet.mem_range.mp hy.2
  obtain ⟨ex,ey⟩ := ZFSet.pair_inj.mp hJ
  have e : i=j := Subtype.ext ex.symm
  apply Subtype.ext
  rw [e]
  exact ey.symm

end HCUniverse
end InvariantsUniversality.GregoryFragment

namespace InvariantsUniversality.GregoryFragment.HCUniverse

/-- The actual finite von Neumann numerals used in the eventual
omega-standard countable submodel. -/
def natCode : ℕ→ZFSet.{u}
  | 0 => ∅
  | n+1 => insert (natCode n) (natCode n)

theorem natCode_hereditary (n : ℕ) : ZFHereditaryCountable (natCode n : ZFSet.{u}) := by
  induction n with
  | zero => exact ZFHereditaryCountable.empty
  | succ n ih => exact ZFHereditaryCountable.insert ih ih

theorem mem_natCode_iff {a : ZFSet.{u}} (n : ℕ) :
    a ∈ natCode n ↔ ∃ i<n, a=natCode i := by
  induction n with
  | zero => simp [natCode]
  | succ n ih =>
    rw [natCode,ZFSet.mem_insert_iff,ih]
    constructor
    · rintro (rfl|⟨i,hi,rfl⟩)
      · exact ⟨n,Nat.lt_succ_self n,rfl⟩
      · exact ⟨i,by omega,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      by_cases e : i=n
      · exact Or.inl (by rw [e])
      · exact Or.inr ⟨i,by omega,rfl⟩

theorem natCode_injective : Injective (natCode : ℕ→ZFSet.{u}) := by
  intro i j e
  by_contra h
  rcases lt_or_gt_of_ne h with hl|hl
  · have hm : natCode i ∈ (natCode j : ZFSet.{u}) := (mem_natCode_iff j).mpr ⟨i,hl,rfl⟩
    rw [e] at hm
    exact ZFSet.mem_asymm hm hm
  · have hm : natCode j ∈ (natCode i : ZFSet.{u}) := (mem_natCode_iff i).mpr ⟨j,hl,rfl⟩
    rw [e] at hm
    exact ZFSet.mem_asymm hm hm

noncomputable def omega : HCUniverse.{u} :=
  ⟨ZFSet.range natCode,ZFHereditaryCountable.range natCode natCode_hereditary⟩

theorem mem_omega_iff (x : ZFSet.{u}) : x ∈ omega.val ↔ ∃ n, x=natCode n := by
  exact ZFSet.mem_range.trans ⟨fun ⟨i,e⟩=>⟨i,e.symm⟩,fun ⟨i,e⟩=>⟨i,e.symm⟩⟩

/-- Each HC object is internally countable. A genuine graph
from a genuine subset of the model's omega is onto it, with
no extraneous pair entries. This includes the empty object. -/
theorem internally_countable (S : HCUniverse.{u}) :
    ∃ dom graph : HCUniverse.{u}, dom.val ⊆ omega.val ∧
      (∀ p ∈ graph.val, ∃ x∈dom.val, ∃ y∈S.val, p=ZFSet.pair x y) ∧
      (∀ x ∈ dom.val, ∃! y, y∈S.val ∧ ZFSet.pair x y ∈ graph.val) ∧
      ∀ y ∈ S.val, ∃ x∈dom.val, ZFSet.pair x y∈graph.val := by
  let I := (S.val : Set ZFSet.{u})
  let _ : Countable I := S.property.countable
  by_cases non : Nonempty I
  · let _ : Nonempty I := non
    obtain ⟨f,hf⟩ := exists_surjective_nat I
    let pairs (i : ℕ) := ZFSet.pair (natCode i) (f i).val
    let G : HCUniverse.{u} := ⟨ZFSet.range pairs,ZFHereditaryCountable.range pairs (fun i=>
      ZFHereditaryCountable.pair (natCode_hereditary i) (S.property.child (f i).property))⟩
    refine ⟨omega,G,fun _ h=>h,?_,?_,?_⟩
    · intro p hp
      obtain ⟨i,e⟩ := ZFSet.mem_range.mp hp
      exact ⟨natCode i,(mem_omega_iff _).mpr ⟨i,rfl⟩,(f i).val,(f i).property,e.symm⟩
    · intro x hx
      obtain ⟨i,rfl⟩ := (mem_omega_iff x).mp hx
      refine ⟨(f i).val,⟨(f i).property,ZFSet.mem_range_self (f:=pairs) i⟩,fun y hy=>?_⟩
      obtain ⟨j,hJ⟩ := ZFSet.mem_range.mp hy.2
      obtain ⟨e₁,e₂⟩ := ZFSet.pair_inj.mp hJ
      have ee : j=i := natCode_injective e₁
      exact ee ▸ e₂.symm
    · intro y hy
      obtain ⟨i,hi⟩ := hf ⟨y,hy⟩
      refine ⟨natCode i,(mem_omega_iff _).mpr ⟨i,rfl⟩,?_⟩
      change ZFSet.pair (natCode i) y ∈ ZFSet.range pairs
      have hY : (f i).val=y := congrArg Subtype.val hi
      rw [← hY]
      exact ZFSet.mem_range_self (f:=pairs) i
  · let E : HCUniverse.{u} := ⟨∅,ZFHereditaryCountable.empty⟩
    refine ⟨E,E,ZFSet.empty_subset _,?_,?_,?_⟩
    · intro p hp
      exact False.elim (ZFSet.notMem_empty p hp)
    · intro x hx
      exact False.elim (ZFSet.notMem_empty x hx)
    · intro y hy
      exact False.elim (non ⟨⟨y,hy⟩⟩)

end InvariantsUniversality.GregoryFragment.HCUniverse

namespace InvariantsUniversality.GregoryFragment.HCUniverse

def empty : HCUniverse.{u} := ⟨∅,ZFHereditaryCountable.empty⟩

def singleton (a : HCUniverse.{u}) : HCUniverse.{u} :=
  ⟨{a.val},ZFHereditaryCountable.insert a.property ZFHereditaryCountable.empty⟩

def unorderedPair (a b : HCUniverse.{u}) : HCUniverse.{u} :=
  ⟨{a.val,b.val},ZFHereditaryCountable.insert a.property
    (ZFHereditaryCountable.insert b.property ZFHereditaryCountable.empty)⟩

def orderedPair (a b : HCUniverse.{u}) : HCUniverse.{u} :=
  ⟨ZFSet.pair a.val b.val,ZFHereditaryCountable.pair a.property b.property⟩

theorem mem_singleton (a b : HCUniverse.{u}) : hcMem a (singleton b) ↔ a=b := by
  simp [hcMem,singleton,Subtype.ext_iff]

theorem mem_unorderedPair (a b c : HCUniverse.{u}) :
    hcMem a (unorderedPair b c) ↔ a=b ∨ a=c := by
  simp [hcMem,unorderedPair,Subtype.ext_iff]

theorem mem_orderedPair (a b c : HCUniverse.{u}) :
    hcMem a (orderedPair b c) ↔ a=singleton b ∨ a=unorderedPair b c := by
  simp [hcMem,orderedPair,ZFSet.pair,singleton,unorderedPair,Subtype.ext_iff]

private noncomputable def memberOptions (a : HCUniverse.{u}) :
    ℕ → Option (a.val : Set ZFSet.{u}) := by
  let _ : Countable (a.val : Set ZFSet.{u}) := a.property.countable.to_subtype
  exact Classical.choose (exists_surjective_nat (Option (a.val : Set ZFSet.{u})))

private theorem memberOptions_surj (a : HCUniverse.{u}) : Surjective (memberOptions a) := by
  let _ : Countable (a.val : Set ZFSet.{u}) := a.property.countable.to_subtype
  exact Classical.choose_spec (exists_surjective_nat (Option (a.val : Set ZFSet.{u})))

noncomputable def memberEnumeration (n : ℕ) (a : HCUniverse.{u}) : HCUniverse.{u} :=
  (memberOptions a n).elim empty fun v => ⟨v.val,a.property.child v.property⟩

theorem memberEnumeration_cover (a b : HCUniverse.{u}) (hb : hcMem b a) :
    ∃ n, memberEnumeration n a=b := by
  obtain ⟨n,hn⟩ := memberOptions_surj a (some ⟨b.val,hb⟩)
  exact ⟨n,by simp [memberEnumeration,hn]⟩

noncomputable def realCode (q : ℕ→Bool) : HCUniverse.{u} :=
  ⟨omega.val.sep (fun a=>∃ n, a=natCode n ∧ q n=true),
    omega.property.subset ZFSet.sep_subset⟩

theorem mem_realCode (q : ℕ→Bool) (a : HCUniverse.{u}) :
    hcMem a (realCode q) ↔ ∃ n, a.val=natCode n ∧ q n=true := by
  change a.val ∈ omega.val.sep (fun x=>∃ n, x=natCode n ∧ q n=true) ↔ _
  rw [ZFSet.mem_sep]
  exact ⟨And.right,fun h=>⟨(mem_omega_iff a.val).mpr
    (by obtain ⟨n,hn,_⟩ := h; exact ⟨n,hn⟩),h⟩⟩

instance membership_wellFounded : WellFounded (hcMem : HCUniverse.{u}→HCUniverse.{u}→Prop) :=
  InvImage.wf Subtype.val ZFSet.mem_wf

noncomputable def rank (a : HCUniverse.{u}) : Ordinal.{u+1} :=
  WellFounded.rank hcMem a

theorem rank_strict (a b : HCUniverse.{u}) (h : hcMem a b) : rank a < rank b :=
  WellFounded.rank_lt_of_rel h

theorem rank_cofinal (a : HCUniverse.{u}) (t : Ordinal.{u+1}) (h : t<rank a) :
    ∃ b, hcMem b a ∧ t≤rank b := by
  change t < WellFounded.rank hcMem a at h
  rw [WellFounded.rank_eq] at h
  obtain ⟨⟨b,hb⟩,hle⟩ := Ordinal.lt_iSup_iff.mp h
  exact ⟨b,hb,Order.lt_succ_iff.mp hle⟩

/-- Actual physical range of one rank-minimum witness per source
member. Every collected element is used, not just coverage. -/
theorem least_rank_collection (a : HCUniverse.{u}) (Q : HCUniverse.{u}→HCUniverse.{u}→Prop)
    (h : ∀ x, hcMem x a → ∃ y, Q x y) :
    ∃ b : HCUniverse.{u}, (∀ x, hcMem x a → ∃ y, hcMem y b ∧ Q x y) ∧
      ∀ y, hcMem y b → ∃ x, hcMem x a ∧ Q x y ∧ ∀ z, Q x z → rank y≤rank z := by
  let I := (a.val : Set ZFSet.{u})
  let _ : Countable I := a.property.countable.to_subtype
  let source (i : I) : HCUniverse.{u} := ⟨i.val,a.property.child i.property⟩
  have wf : WellFounded (fun y z : HCUniverse.{u} => rank y < rank z) :=
    InvImage.wf rank wellFounded_lt
  have need (i : I) : ∃ y, Q (source i) y ∧ ∀ z, Q (source i) z → rank y≤rank z := by
    obtain ⟨legacy,hl⟩ := h (source i) i.property
    obtain ⟨y,hy,hm⟩ := wf.has_min {z | Q (source i) z} ⟨legacy,hl⟩
    exact ⟨y,hy,fun z hz=>le_of_not_gt (hm z hz)⟩
  choose pick hp hmin using need
  let values (i : I) := (pick i).val
  let b : HCUniverse.{u} := ⟨ZFSet.range values,
    ZFHereditaryCountable.range values (fun i=>(pick i).property)⟩
  refine ⟨b,?_,?_⟩
  · intro x hx
    let i : I := ⟨x.val,hx⟩
    refine ⟨pick i,?_,hp i⟩
    change values i ∈ ZFSet.range values
    exact ZFSet.mem_range_self (f:=values) i
  · intro y hy
    change y.val ∈ ZFSet.range values at hy
    obtain ⟨i,hi⟩ := ZFSet.mem_range.mp hy
    have hEq : pick i=y := Subtype.ext hi
    exact ⟨source i,i.property,hEq ▸ hp i,hEq ▸ hmin i⟩

end InvariantsUniversality.GregoryFragment.HCUniverse
