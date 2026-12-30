import B2IndexSupport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}

/-- Code of ∀ z, ¬∀ y, (B y → y ∈ z). Node 2 is its inner boundedness test. -/
def cutSlots : List (Nat × Nat × Nat) :=
  [(7,0,1),(5,1,2),(6,1,3),(7,2,4),(5,4,5),(6,4,6),(4,5,0),(2,6,0),(3,6,1)]

def cutHeights : List (Nat × Nat) := [(0,4),(1,3),(2,2),(3,0),(4,1),(5,0),(6,0)]

theorem cutSlot_function {a b c i : Nat} (l : (a,i,b) ∈ cutSlots)
    (r : (a,i,c) ∈ cutSlots) : b = c := by
  simp [cutSlots] at l r
  omega

theorem cutSlot_rank {a b i : Nat} (l : (a,i,b) ∈ cutSlots) (ch : 5 ≤ a) :
    ∃ u v, (i,u) ∈ cutHeights ∧ (b,v) ∈ cutHeights ∧ v < u := by
  simp [cutSlots] at l
  rcases l with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals first | omega | simp [cutHeights]

theorem cutSlot_profile (i : Nat) (u : i ≠ 5) :
    ∃ f : Formula, ∀ t, (∃ j, (t,i,j) ∈ cutSlots) ↔ ∃ j, (t,i,j) ∈ sharpFormulaReads i f := by
  by_cases p : i = 0 ∨ i = 2
  · refine ⟨.all .bot,fun t => ?_⟩
    simp [cutSlots,sharpFormulaReads,exists_or]
    omega
  by_cases q : i = 1 ∨ i = 4
  · refine ⟨.imp .bot .bot,fun t => ?_⟩
    simp [cutSlots,sharpFormulaReads,exists_or]
    omega
  by_cases r : i = 6
  · refine ⟨.mem 0 1,fun t => ?_⟩
    simp [cutSlots,sharpFormulaReads,exists_or]
    omega
  refine ⟨.bot,fun t => ?_⟩
  simp [cutSlots,sharpFormulaReads,exists_or]
  omega


end IU13B2.Dyadic.InternalTree.Loom
