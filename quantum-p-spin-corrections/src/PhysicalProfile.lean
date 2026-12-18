module

public import PhysicalSlot
@[expose] public section

noncomputable section
open Finset Filter Topology
namespace Paper3.PhysicalGlue
open Paper3.Labels
variable {n : ℕ}

/-- At a cut present before closure, each site's right count is uniquely determined by the
    total half-count and freely chosen left count. -/
abbrev FeasCut (n : ℕ) := {a : Profile n × Profile n // ∀ i, a.2 i ≤ 2*a.1 i}
abbrev ClosedPair (n : ℕ) := {a : Profile n × Profile n // ∀ i, (a.1 i + a.2 i)%2 = 0}

def FeasCut.toPair (a : FeasCut n) : ClosedPair n :=
  ⟨(a.val.2,fun i => 2*a.val.1 i-a.val.2 i),by
    intro i
    change (a.val.2 i + (2*a.val.1 i-a.val.2 i)) %2=0
    have h := a.property i
    omega⟩

def ClosedPair.toCut (a : ClosedPair n) : FeasCut n :=
  ⟨(fun i => (a.val.1 i+a.val.2 i)/2,a.val.1),by
    intro i
    change a.val.1 i ≤ 2*((a.val.1 i+a.val.2 i)/2)
    have h := a.property i
    omega⟩

def closed_cut_equiv (n : ℕ) : FeasCut n ≃ ClosedPair n where
  toFun := FeasCut.toPair
  invFun := ClosedPair.toCut
  left_inv a := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      change (a.val.2 i+(2*a.val.1 i-a.val.2 i))/2 = a.val.1 i
      have h := a.property i
      omega
    · rfl
  right_inv a := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      change 2*((a.val.1 i+a.val.2 i)/2)-a.val.1 i = a.val.2 i
      have h := a.property i
      omega

theorem closed_cut_jump_count (a : FeasCut n) :
    (∑ i, (closed_cut_equiv n a).val.1 i) + (∑ i, (closed_cut_equiv n a).val.2 i) =
    2*(∑ i, a.val.1 i) := by
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  change a.val.2 i + (2*a.val.1 i-a.val.2 i) = 2*a.val.1 i
  have h := a.property i
  omega

def closed_cut_cap_equiv (n K : ℕ) :
    {a : FeasCut n // 2*(∑ i, a.val.1 i) < K} ≃
      {a : ClosedPair n // (∑ i, a.val.1 i)+(∑ i, a.val.2 i) < K} :=
  (closed_cut_equiv n).subtypeEquiv (fun a => by rw [closed_cut_jump_count])

theorem physical_close_pair (k l : Profile n) (x : Spin n) :
    finalSpin (site l) (finalSpin (site k) x) = x ↔ ∀ i, (k i+l i)%2=0 := by
  rw [closure_global]
  simp only [site_count]

#print axioms closed_cut_cap_equiv
#print axioms physical_close_pair
end Paper3.PhysicalGlue

