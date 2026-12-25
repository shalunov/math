import IUGregoryActualNamedClosedWitnessCore

namespace InvariantsUniversality.GregoryCollapse
open Set Function
open InvariantsUniversality.GregoryFragment InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.OpenJoining1042.GuardedTrees
open InvariantsUniversality.OpenJoining1042.RawGuard
open InvariantsUniversality.OpenJoining1042.OneHot
open scoped Classical

namespace NamedClosedWitness

def bankAnd (c d : EnumerationTest) : EnumerationTest :=
  .conjunction fun i=>if i=0 then c else d

theorem bankAnd_eval (x : ValueList) (c d : EnumerationTest) :
    (bankAnd c d).eval x ↔ c.eval x ∧ d.eval x := by
  change (∀ i : ℕ, (if i=0 then c else d).eval x) ↔ _
  refine ⟨fun h=>⟨by simpa using h 0,by simpa using h 1⟩,?_⟩
  rintro ⟨hc,hd⟩ i
  by_cases z : i=0
  · simpa [z] using hc
  · simpa [z] using hd

def bankOr (c d : EnumerationTest) : EnumerationTest :=
  .neg (bankAnd (.neg c) (.neg d))

theorem bankOr_eval (x : ValueList) (c d : EnumerationTest) :
    (bankOr c d).eval x ↔ c.eval x ∨ d.eval x := by
  change ¬ (bankAnd (.neg c) (.neg d)).eval x ↔ _
  rw [bankAnd_eval]
  change ¬ (¬ c.eval x ∧ ¬ d.eval x) ↔ _
  simp only [not_and_or,not_not]

def bankTrue : EnumerationTest :=
  .neg (bankAnd (.atom 0 0 false) (.atom 0 0 true))

theorem bankTrue_eval (x : ValueList) : bankTrue.eval x := by
  change ¬ (bankAnd (.atom 0 0 false) (.atom 0 0 true)).eval x
  rw [bankAnd_eval]
  rintro ⟨f,t⟩
  exact Bool.false_ne_true (f.symm.trans t)

def bankAllFin (n : ℕ) (c : Fin n→EnumerationTest) : EnumerationTest :=
  .conjunction fun i=>if h : i<n then c ⟨i,h⟩ else bankTrue

theorem bankAllFin_eval (x : ValueList) (n : ℕ) (c : Fin n→EnumerationTest) :
    (bankAllFin n c).eval x ↔ ∀ i,(c i).eval x := by
  change (∀ i : ℕ, (if h : i<n then c ⟨i,h⟩ else bankTrue).eval x) ↔ _
  constructor
  · intro h i
    have z := h i.val
    rw [dite_eq_left i.isLt] at z
    exact z
  · intro h i
    by_cases hi : i<n
    · rw [dite_eq_left hi]
      exact h ⟨i,hi⟩
    · rw [dite_eq_right hi]
      exact bankTrue_eval x

def bankDigit (i k : ℕ) : EnumerationTest :=
  bankOr
    (bankAnd (.atom (2*i+1) k true)
      (bankAllFin k (fun l=>.atom (2*i+1) l.val false)))
    (if k=0 then .conjunction (fun l=>.atom (2*i+1) l false) else .neg bankTrue)

theorem decodeJoinedWitness_as_first (q : ValueList) (i : ℕ) :
    decodeJoinedWitness q i=firstNat (fun k=>q i k=true) := by
  change firstNat (fun k=>joinedWitnessBits q (Nat.pair i k)=true)=_
  simp [joinedWitnessBits]

theorem bankDigit_eval (q : ValueList) (i k : ℕ) :
    (bankDigit i k).eval q ↔ decodeJoinedWitness (oddRead q) i=k := by
  rw [bankDigit,bankOr_eval,bankAnd_eval,bankAllFin_eval,
    decodeJoinedWitness_as_first,firstNat_eq_iff]
  have finite (a : ℕ) :
      (∀ l : Fin a,q (2*i+1) l.val=false) ↔ ∀ l<a,¬ q (2*i+1) l=true := by
    constructor
    · intro h l hl
      exact fun e=>Bool.false_ne_true ((h ⟨l,hl⟩).symm.trans e)
    · intro h l
      cases e : q (2*i+1) l.val
      · rfl
      · exact (h _ l.isLt e).elim
  have all :
      (∀ l : ℕ,q (2*i+1) l=false) ↔ ∀ l : ℕ,¬ q (2*i+1) l=true := by
    constructor
    · intro h l e
      exact Bool.false_ne_true ((h l).symm.trans e)
    · intro h l
      cases e : q (2*i+1) l
      · rfl
      · exact (h l e).elim
  have right : (if k=0 then EnumerationTest.conjunction
        (fun l=>.atom (2*i+1) l false) else .neg bankTrue).eval q ↔
      (∀ l : ℕ,¬ q (2*i+1) l=true) ∧ k=0 := by
    by_cases z : k=0
    · rw [ite_eq_left z]
      exact all.trans ⟨fun h=>⟨h,z⟩,And.left⟩
    · rw [ite_eq_right z]
      change ¬ bankTrue.eval q ↔ _
      exact ⟨fun h=>(h (bankTrue_eval q)).elim,fun h=>(z h.2).elim⟩
  exact or_congr (and_congr Iff.rfl (finite k)) right

def bankMatch (b : ForbiddenCylinder) : EnumerationTest :=
  bankAnd
    (bankAllFin b.width (fun i=>bankAllFin b.width (fun j=>.atom (2*i.val) j.val (b.bits i j))))
    (bankAllFin b.width (fun i=>bankDigit i.val (b.digits i)))

theorem bankMatch_eval (q : ValueList) (b : ForbiddenCylinder) :
    (bankMatch b).eval q ↔ b.matches (evenRead q) (decodeJoinedWitness (oddRead q)) := by
  unfold bankMatch
  refine (bankAnd_eval q _ _).trans (and_congr ?_ ?_)
  · exact (bankAllFin_eval q _ _).trans (forall_congr' fun i=>bankAllFin_eval q _ _)
  · exact (bankAllFin_eval q _ _).trans (forall_congr' fun i=>bankDigit_eval q i.val (b.digits i))

noncomputable def bankCode (e : ℕ→ForbiddenCylinder) (F : Set ForbiddenCylinder) :
    EnumerationTest :=
  .conjunction fun n=>if e n∈F then .neg (bankMatch (e n)) else bankTrue

theorem bankCode_eval (e : ℕ→ForbiddenCylinder) (onto : Surjective e)
    (F : Set ForbiddenCylinder) (q : ValueList) :
    (bankCode e F).eval q ↔ AvoidsForbidden F (evenRead q) (decodeJoinedWitness (oddRead q)) := by
  change (∀ n, (if e n∈F then .neg (bankMatch (e n)) else bankTrue).eval q) ↔ _
  constructor
  · intro h b hb hit
    obtain ⟨j,rfl⟩ := onto b
    have t := h j
    rw [ite_eq_left hb] at t
    exact t ((bankMatch_eval q (e j)).mpr hit)
  · intro avoid j
    by_cases h : e j∈F
    · rw [ite_eq_left h]
      exact fun m=>avoid (e j) h ((bankMatch_eval q (e j)).mp m)
    · rw [ite_eq_right h]
      exact bankTrue_eval q

universe bankV
theorem joinedWitness_bankCodeTop_iff_probes {B : Type bankV} [CompleteBooleanAlgebra B]
    (V : ℕ→ℕ→B) (W : DigitPartition B)
    (e : ℕ→ForbiddenCylinder) (onto : Surjective e) (F : Set ForbiddenCylinder) :
    enumerationBooleanValue (joinedWitnessName V W) (bankCode e F)=⊤ ↔
      ∀ b∈F,probe V W b=⊥ :=
  joinedWitness_exact_codeTop_iff_probes V W
    {p | AvoidsForbidden F p.1 p.2} F (bankCode e F)
    (fun _ _=>Iff.rfl) (bankCode_eval e onto F)

end NamedClosedWitness
end InvariantsUniversality.GregoryCollapse
