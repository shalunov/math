import IUGregoryConstructActualDirectParser
import IUGregoryActualRawBankDepends
import IUGregoryActualCanonicalSharedTypedRawShape
import Lean.Elab.Tactic.Omega

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment
/-- Exact unordered pairing follows from the actual ordered-pair
axiom by reading its second component set, not by a graph convention. -/
theorem unordered_pairing_of_actual_ordered_pairs {E : ℕ→ℕ→Bool}
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) : ExactRawPairing (rawMem E) := by
  intro a b
  obtain ⟨p,s,t,_,ht,_⟩ := pair a b
  exact ⟨t,ht⟩

namespace RawBank

private def supportWeight (n i : ℕ) : ℕ :=
  if i=0 then 5 else if i=1 then 3 else if i=2 then (if n=0 then 5 else 2) else if n=0 then 4 else 0

private theorem support_weight_decreases {B : RawBank} (h : B.HasTrueSupport)
    {n i m j : ℕ} (hi : i<4) (e : B.Depends (m,j) (n,i)) :
    j<4 ∧ supportWeight m j<supportWeight n i := by
  have shape : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases shape with rfl|rfl|rfl|rfl
  · have code : B.inst n 0=.neg 1 := h n (0 : Fin 4)
    have he : (m,j)=(n,1) := by simpa [RawBank.Depends,code] using e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    simp [supportWeight]
  · have code : B.inst n 1=.existsOne 2 := h n (1 : Fin 4)
    have he : (m,j)=(n+1,2) := by simpa [RawBank.Depends,code] using e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    simp [supportWeight]
  · have code : B.inst n 2=.neg 3 := h n (2 : Fin 4)
    have he : (m,j)=(n,3) := by simpa [RawBank.Depends,code] using e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    cases m <;> simp [supportWeight]
  · cases n with
    | zero =>
      have code : B.inst 0 3=.neg 1 := h 0 (3 : Fin 4)
      have he : (m,j)=(0,1) := by simpa [RawBank.Depends,code] using e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simp [supportWeight]
    | succ n =>
      have code : B.inst (n+1) 3=.equal 0 0 := h (n+1) (3:Fin 4)
      simp [RawBank.Depends,code] at e

private theorem support_acc {B : RawBank} (support : B.HasTrueSupport) (n i : ℕ) (hi : i<4) :
    Acc B.Depends (n,i) := by
  have bound (k : ℕ) : ∀ m j,j<4 → supportWeight m j=k → Acc B.Depends (m,j) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro m j hj e
      refine .intro _ (fun a ha=>?_ )
      rcases a with ⟨l,b⟩
      obtain ⟨hb,less⟩ := support_weight_decreases support hj ha
      exact ih _ (e ▸ less) l b hb rfl
  exact bound (supportWeight n i) n i hi rfl

/-- No global syntax well-foundedness premise is needed for a
valid local physical parser of an actual well-founded membership
presentation. Real physical children descend through the actual
pair (or set body), and a padded support read is finite. -/
theorem validDirectParser_depends_wf
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {atom neg binder all : ℕ} {B : RawBank}
    (h : B.ValidDirectParser E nums atom neg binder all) (wf : WellFounded (rawMem E)) :
    WellFounded B.Depends := by
  let R := rawMem E
  have edgeAcc (q : ℕ) : Acc (Relation.TransGen R) q := by
    have acc := wf.apply q
    induction acc with
    | intro q _ ih =>
      refine .intro q (fun p e=>?_)
      cases e with
      | single h => exact ih _ h
      | tail h₁ h₂ => exact (ih _ h₂).inv h₁
  have phys (x : ℕ) (hx : Acc (Relation.TransGen R) x) : ∀ n,Acc B.Depends (n,x+4) := by
    induction hx with
    | intro x _ ih =>
      intro n
      refine .intro _ (fun a e=>?_ )
      by_cases sh : anyActualDirectShape E nums atom neg binder all n x
      · rcases sh with ⟨k,l,m,stamp⟩|⟨c,shape⟩|⟨c,shape⟩|⟨C,shape⟩
        · have code := (h.2 n x).1 k l m stamp
          simp [RawBank.Depends,code] at e
        · have code := (h.2 n x).2.1 c shape
          have ec : a=(n,c+4) := by simpa [RawBank.Depends,code] using e
          rw [ec]
          exact ih c shape.snd_below n
        · have code := (h.2 n x).2.2.1 c shape
          have ec : a=(n+1,c+4) := by simpa [RawBank.Depends,code] using e
          rw [ec]
          exact ih c shape.snd_below (n+1)
        · obtain ⟨code,each⟩ := (h.2 n x).2.2.2.1 C shape
          have hChild : ∃ j,a=(n,B.conjunct n (x+4) j) := by simpa [RawBank.Depends,code] using e
          obtain ⟨j,rfl⟩ := hChild
          rw [each j]
          by_cases hj : R j C
          · rw [ite_eq_left hj]
            exact ih j ((Relation.TransGen.single hj).trans shape.snd_below) n
          · rw [ite_eq_right hj]
            exact support_acc h.1 n 0 (by decide)
      · have code := (h.2 n x).2.2.2.2 sh
        have ec : a=(n,1) := by simpa [RawBank.Depends,code] using e
        rw [ec]
        exact support_acc h.1 n 1 (by decide)
  refine ⟨fun ⟨n,i⟩=>?_⟩
  by_cases hi : i<4
  · exact support_acc h.1 n i hi
  · obtain ⟨j,rfl⟩ : ∃ j,i=j+4 := ⟨i-4,by omega⟩
    exact phys j (edgeAcc j) n

end RawBank
end InvariantsUniversality.GregoryFragment
