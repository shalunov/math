import IU821Read
import IU821Choice

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z}

/-- The internal family of all graph-coded finite histories. -/
def histories (M : Z) : Z :=
  ZFSet.sep (fun t => ∃ j ∈ numbers, DomainAt t j ∧ FunctionOn j numbers t)
    (ipow M (prod numbers numbers))

theorem histories_mem (z : ZFModel M) : histories M ∈ M := by
  apply z.separate (z.ipow_mem (z.ground.prod z.infinity z.infinity))
    [numbers] (by simp [z.infinity])
  let C := root M [numbers]
  have N := param (v:=[numbers]) z.infinity 0 (by simp) rfl
  apply bex z N.lift
  apply Expresses.conj
  · unfold DomainAt
    apply ball z N.lift.lift
    apply Expresses.iff (C.more.more.here.mem C.more.here.lift)
    apply bex z N.lift.lift.lift
    exact (C.more.more.here.lift.opair C.more.more.more.here z).mem C.here.lift.lift.lift
  exact expressesFunctionOn z C.more.here N.lift.lift C.here.lift

theorem histories_words : Words (histories M) := by
  intro t ht
  obtain ⟨hm,j,hj,dom,fn⟩ := mem_sep.mp ht
  obtain ⟨n,rfl⟩ := mem_range.mp hj
  have ex (i : ℕ) : ∃ k : ℕ, i < n → pair (nat i) (nat k) ∈ t := by
    by_cases h : i < n
    · obtain ⟨b,hb,r,_⟩ := fn _ (nat_nat.mpr h)
      obtain ⟨k,rfl⟩ := mem_range.mp hb
      exact ⟨k,fun _ => r⟩
    exact ⟨0,fun a => (h a).elim⟩
  choose p hp using ex
  refine ⟨before p n,ZFSet.ext fun u => ?_⟩
  constructor
  · intro h
    obtain ⟨i,hi,b,hb,rfl⟩ := mem_prod.mp ((mem_ipow.mp hm).1 h)
    have l := (dom _ hi).mpr ⟨b,hb,h⟩
    obtain ⟨i,rfl⟩ := mem_range.mp hi
    obtain ⟨b,rfl⟩ := mem_range.mp hb
    obtain ⟨a,_,_,un⟩ := fn _ l
    have il := nat_nat.mp l
    exact before_digit.mpr ⟨il,nat_injective ((un _ (nat_mem_numbers _) (hp i il)).trans
      (un _ (nat_mem_numbers b) h).symm)⟩
  · intro h
    obtain ⟨k,rfl⟩ := mem_range.mp h
    have e := (before_digit (p:=p) (m:=n) (n:=k.val) (k:=(before p n).get k)).mp
      (mem_range.mpr ⟨k,rfl⟩)
    rw [← e.2]
    exact hp _ e.1

theorem histories_before (z : ZFModel M) (p : ℕ → ℕ) (n : ℕ) :
    listCode (before p n) ∈ histories M := by
  refine mem_sep.mpr ⟨mem_ipow.mpr ⟨?_,listCode_mem z _⟩,_,
    nat_mem_numbers n,(domain_before p n n).mpr rfl,?_⟩
  · intro u h
    obtain ⟨k,rfl⟩ := mem_range.mp h
    exact pair_mem_prod.mpr ⟨nat_mem_numbers _,nat_mem_numbers _⟩
  · intro a ha
    obtain ⟨i,l,rfl⟩ := in_nat ha
    refine ⟨_,nat_mem_numbers (p i),before_digit.mpr ⟨l,rfl⟩,?_⟩
    intro b hb h
    obtain ⟨k,rfl⟩ := mem_range.mp hb
    exact congrArg nat (before_digit.mp h).2.symm

theorem list_history (z : ZFModel M) (w : List ℕ) : listCode w ∈ histories M := by
  let p := fun i : ℕ => w[i]?.getD 0
  have e : w = before p w.length := by
    apply List.ext_getElem
    · simp [before]
    · intro j h _
      simp [before,p]
  rw [e]; exact histories_before z _ _

/-- Any downward closed predicate on finite histories expressible in
the model admits a branch internally as soon as it admits one externally. -/
theorem reflect_history (z : ZFModel M) (v : List Z) (hv : ∀ x ∈ v, x ∈ M)
    (P : Z → Prop) (f : (root M v).more.Expresses (fun a => P a.1.val))
    (mon : ∀ t u : Z, t ⊆ u → P u → P t)
    {p : ℕ → ℕ} (h : ∀ n, P (listCode (before p n))) :
    ∃ q, playIn M q ∧ ∀ n, P (listCode (before q n)) := by
  have hx := z.separate (histories_mem z) v hv P f
  have w : Words (ZFSet.sep P (histories M)) := fun _ hu =>
    histories_words _ (mem_sep.mp hu).1
  obtain ⟨q,hq,k⟩ := internalBranch z hx w
    (fun _ hu u su => mem_sep.mpr ⟨list_history z u,mon _ _ su (mem_sep.mp hu).2⟩)
    (p:=p) (fun n => mem_sep.mpr ⟨histories_before z p n,h n⟩)
  exact ⟨q,hq,fun n => (mem_sep.mp (k n)).2⟩

end IU821Internal

