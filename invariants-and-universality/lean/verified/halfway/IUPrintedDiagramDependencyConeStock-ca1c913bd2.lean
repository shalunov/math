import IUPrintedPairAddressParentRecordStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def Shape.DependenciesIn {a : Ordinal.{u}} {r : Rank a} (c : Shape r)
    (T : Before r→ℕ→Prop) (f : c.Entry) (i : ℕ) : Prop :=
  match c with
  | .base _ => True
  | .successor p _ pa => (∀ j,f j=true → T p j) ∧
    (match pa with
      | none => True
      | some k => T k.rank (k.parent i))
  | .limit _ ladder code => ∀ n,T (ladder n) (prefixRead n (code n) f)

theorem shapeEq_dependency_congr {a : Ordinal.{u}} {r : Rank a} (c : Shape r)
    (T U : Before r→ℕ→Prop) (R Q : Before r→ℕ→ℕ→Prop)
    (f g : c.Entry) (i j : ℕ)
    (hf : c.DependenciesIn T f i) (hg : c.DependenciesIn U g j)
    (h : ∀ p k l,T p k→U p l→(R p k l↔Q p k l)) :
    shapeEq c R f g i j ↔ shapeEq c Q f g i j := by
  cases c with
  | base => rfl
  | successor p _ pa =>
    have hN : neighborEq (R p) f g ↔ neighborEq (Q p) f g := by
      constructor
      · intro hp
        constructor
        · intro k hk
          obtain ⟨l,hl,hr⟩ := hp.1 k hk
          exact ⟨l,hl,(h p k l (hf.1 k hk) (hg.1 l hl)).mp hr⟩
        · intro l hl
          obtain ⟨k,hk,hr⟩ := hp.2 l hl
          exact ⟨k,hk,(h p k l (hf.1 k hk) (hg.1 l hl)).mp hr⟩
      · intro hp
        constructor
        · intro k hk
          obtain ⟨l,hl,hr⟩ := hp.1 k hk
          exact ⟨l,hl,(h p k l (hf.1 k hk) (hg.1 l hl)).mpr hr⟩
        · intro l hl
          obtain ⟨k,hk,hr⟩ := hp.2 l hl
          exact ⟨k,hk,(h p k l (hf.1 k hk) (hg.1 l hl)).mpr hr⟩
    have hP : parentEq R pa i j ↔ parentEq Q pa i j := by
      cases pa with
      | none => rfl
      | some k => exact h k.rank _ _ hf.2 hg.2
    exact and_congr hN hP
  | limit _ p e =>
    exact forall_congr' (fun n=>h (p n) _ _ (hf n) (hg n))

/-- Replacement outside the genuine dependency cone cannot change
semantic comparison. The cone closes under positive neighbor
incidence, the actual address parent, and every decoded limit rung.
No encoding, injectivity, full-roster equality or Borel premise is
imposed on the off-cone slots. -/
theorem vertexEq_of_reading_dependency_cones {a : Ordinal.{u}} (D : DiagramSpec a)
    (x y x' y' : Diagram D) (T U : Rank a→ℕ→Prop)
    (hx : ∀ r i,T r i→x r i=x' r i) (hy : ∀ r i,U r i→y r i=y' r i)
    (hT : ∀ r i,T r i→(D.shape r).DependenciesIn (fun p=>T p.1) (x r i) i)
    (hU : ∀ r i,U r i→(D.shape r).DependenciesIn (fun p=>U p.1) (y r i) i)
    (r : Rank a) (i j : ℕ) (hi : T r i) (hj : U r j) :
    vertexEq D x y r i j ↔ vertexEq D x' y' r i j := by
  revert i j
  let wf : WellFounded (fun r s : Rank a=>r.1<s.1) := InvImage.wf Subtype.val wellFounded_lt
  induction r using wf.induction with
  | h r ind =>
    intro i j hi hj
    rw [vertexEq_unfold D x y,vertexEq_unfold D x' y',←hx _ _ hi,←hy _ _ hj]
    exact shapeEq_dependency_congr (D.shape r) _ _ _ _ _ _ _ _
      (hT _ _ hi) (hU _ _ hj) (fun p=>ind p.1 p.2)

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.vertexEq_of_reading_dependency_cones
