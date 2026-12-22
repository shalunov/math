module
public import StrictChowCoefficients14
@[expose] public section
noncomputable section
open Set Topology
open scoped Classical
namespace EAC.ResultI.Return14
variable {q N m : ℕ}

def scaledRecord (v : HExp q N m) (c : Vec m) (D : Vec N) : Vec m :=
  fun i=>c i * ∏b : Fin q×Fin N,D b.2 ^ v i b

def scaledRows (D : Vec N) (H : HBlocks q N) : HBlocks q N := fun l j=>H l j * D j

theorem scaled_heval (v : HExp q N m) (c : Vec m) (D : Vec N) (H : HBlocks q N) :
    HEval v (scaledRecord v c D) H = HEval v c (scaledRows D H) := by
  unfold HEval scaledRecord scaledRows
  apply Finset.sum_congr rfl
  intro i hi
  simp only [mul_pow,Finset.prod_mul_distrib]; ring

theorem scaled_through (D : Vec N) (H : HBlocks q N) (z : Vec N) :
    Through (scaledRows D H) z ↔ Through H (fun j=>D j * z j) := by
  simp only [Through,hdot,scaledRows,mul_assoc]

/-- Every genuine diagonal torus translation transports a single finite Chow bank, including
support points at infinity; the entries are multiplied by explicit integral characters,
with no continuity of a component choice. -/
theorem scaled_incidence (v : HExp q N m) (c : Vec m) (Y : Set (Vec N))
    (full : ∀H,HEval v c H=0 ↔ ∃z∈Y,Through H z)
    (D : Vec N) (H : HBlocks q N) :
    HEval v (scaledRecord v c D) H=0 ↔ ∃z∈(fun v : Vec N=>fun j=>D j*v j) '' Y,Through H z := by
  rw [scaled_heval,full]
  constructor
  · rintro ⟨z,mem,h⟩
    exact ⟨_,⟨z,mem,rfl⟩,(scaled_through _ _ _).mp h⟩
  · rintro ⟨_,⟨z,mem,rfl⟩,h⟩
    exact ⟨z,mem,(scaled_through _ _ _).mpr h⟩

def exponentRow (v : HExp q N m) (i : Fin m) : Fin N→ℤ := fun j=>(∑l : Fin q, v i (l,j) : ℕ)

theorem character_weight (v : HExp q N m) (c : Vec m) (ρ : Vec N) (i : Fin m) :
    scaledRecord v c (fun j=>Complex.exp (ρ j)) i
     = c i * Complex.exp (∑j, (exponentRow v i j : ℂ)*ρ j) := by
  unfold scaledRecord exponentRow
  congr 1
  simp_rw [←Complex.exp_nat_mul]
  rw [←Complex.exp_sum]
  congr 1
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro j hj
  push_cast
  rw [Finset.sum_mul]
end EAC.ResultI.Return14
end
