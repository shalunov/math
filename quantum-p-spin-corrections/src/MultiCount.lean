module

public import OpenFullProfile
public import PhysicalOpen
@[expose] public section

noncomputable section
open Finset
namespace Paper3.OpenGlue
open Paper3.PhysicalGlue Paper3.Labels
variable {n : ℕ}

abbrev OneSplit (n j : ℕ) := Σ q : ↥(allCounts n j), LeftFeasible q.val
abbrev PairSplit (n j : ℕ) :=
  Σ ab : ↥(Finset.antidiagonal j), ↥(allCounts n ab.val.1) × ↥(allCounts n ab.val.2)
abbrev FlatOne (n j : ℕ) := {z : Profile n × Profile n //
   ∑ i,z.1 i=j ∧ ∀ i,z.2 i≤z.1 i}
abbrev FlatPair (n j : ℕ) := {z : Profile n × Profile n //
   (∑ i,z.1 i)+(∑ i,z.2 i)=j}

def flattenOne (n j : ℕ) : OneSplit n j ≃ FlatOne n j where
  toFun z := ⟨(z.1.val,z.2.val),mem_counts.mp z.1.property,z.2.property⟩
  invFun z := ⟨⟨z.val.1,mem_counts.mpr z.property.1⟩,⟨z.val.2,z.property.2⟩⟩
  left_inv z := by rcases z with ⟨⟨q,hq⟩,⟨k,hk⟩⟩; rfl
  right_inv z := by rcases z with ⟨⟨q,k⟩,hz⟩; rfl

def flattenPair (n j : ℕ) : PairSplit n j ≃ FlatPair n j where
  toFun z := ⟨(z.2.1.val,z.2.2.val),by
    rw [mem_counts.mp z.2.1.property,mem_counts.mp z.2.2.property]
    exact Finset.mem_antidiagonal.mp z.1.property⟩
  invFun z := ⟨⟨(∑ i,z.val.1 i,∑ i,z.val.2 i),Finset.mem_antidiagonal.mpr z.property⟩,
    ⟨⟨z.val.1,mem_counts.mpr rfl⟩,⟨z.val.2,mem_counts.mpr rfl⟩⟩⟩
  left_inv z := by
    rcases z with ⟨⟨⟨a,b⟩,hab⟩,⟨⟨k,hk⟩,⟨l,hl⟩⟩⟩
    have hka : ∑ i,k i = a := mem_counts.mp hk
    have hlb : ∑ i,l i = b := mem_counts.mp hl
    subst a
    subst b
    rfl
  right_inv z := by rcases z with ⟨⟨k,l⟩,hz⟩; rfl

def flatSplitEquiv (n j : ℕ) : FlatOne n j ≃ FlatPair n j where
  toFun z := ⟨(z.val.2,fun i=>z.val.1 i-z.val.2 i),by
    rw [← sum_add_distrib]
    have hk (i : Fin n) : z.val.2 i + (z.val.1 i-z.val.2 i)=z.val.1 i := Nat.add_sub_of_le (z.property.2 i)
    simp only [hk,z.property.1]⟩
  invFun z := ⟨(z.val.1+z.val.2,z.val.1),by
    exact ⟨by simpa only [Pi.add_apply,sum_add_distrib] using z.property,fun i => by simp⟩⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      exact Nat.add_sub_of_le (z.property.2 i)
    · rfl
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      change z.val.1 i+z.val.2 i-z.val.1 i = z.val.2 i
      omega

def onePairSplitEquiv (n j : ℕ) : OneSplit n j ≃ PairSplit n j :=
  (flattenOne n j).trans ((flatSplitEquiv n j).trans (flattenPair n j).symm)

#print axioms onePairSplitEquiv
end Paper3.OpenGlue

