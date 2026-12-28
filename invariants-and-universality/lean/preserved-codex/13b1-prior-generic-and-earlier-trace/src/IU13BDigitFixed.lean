import IU13BDigitComputation

namespace IU13B1.Digit
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU13B1.Sparse IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective.Candidate
open IU11121.Forcing.Syntax
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 4000000
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ l g o z₀ : M.obj}
open IU13B1.Motion IU13B1.Supports IU13B1.TraceName
variable {L : Presentation P} {a₀ e₀ p₀ z₁ u₀ v₀ x₀ b₀ : M.obj} {yes : Bool} {θ : Formula}
open IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree
variable {b' t' : N.obj}

variable {b₁ t₁ : M.obj}

def Standards (L : Presentation P) (π v b t : M.obj) :=
  ∀ {G}, ∀ g : Generic P G, let ι := checkInclusion L g
    Computes (extension L g) (ι.j π) (ι.j v) (g.name t) (g.name b)

theorem exact_read (L : Presentation P) (a : Standards L π v b t)
    (r' : Readback M T C E b₁ t₁ π v d) (g : Generic P G) (W : M.obj)
    {Z : Set M.obj} (l : Induced M T C E Z)
    (vis : Visible (checkInclusion L g) (g.name W) Z) (ne : Z.Nonempty) :
    let j := checkInclusion L g
    let N := extension L g
    let read := fun x => g.name (translated L W x)
    Computes N (j.j π) (j.j v) (read t₁) (read b₁) ∧
    (read t₁ = g.name t → read b₁ = g.name b) ∧
    (read b₁ ≠ g.name b → ∃ i n, M.mem i M.omega ∧ M.mem n M.omega ∧
       StemCode.Bit M π v i n ∧ ¬(N.mem (j.j i) (read b₁) ↔ N.mem (j.j i) (g.name b)) ∧
         ¬(M.app d n ∈ Z ↔ N.mem (j.j n) (g.name t))) := by
  intro j N read
  obtain ⟨u,m⟩ := r' N j _ _ l vis ne
  have k : Computes N (j.j π) (j.j v) (read t₁) (read b₁) := by
    unfold read
    rw [name_translated,name_translated]
    exact computes u m
  have e := a g
  refine ⟨k,?_,?_⟩
  · intro eq
    rw [eq] at k
    exact k.unique e
  intro neq
  obtain ⟨i,n,hi,hn,bv,di,dn⟩ := k.dependency e (differs k.2.1 e.2.1 neq)
  obtain ⟨i,hi',rfl⟩ := (Reading.digit j i).mp hi
  obtain ⟨n,hn',rfl⟩ := (Reading.digit j n).mp hn
  refine ⟨i,n,hi',hn',(Reading.bit j _ _).mp bv,di,?_⟩
  intro f
  apply dn
  unfold read
  rw [name_translated]
  exact (u.member n).trans ((and_iff_right hn').trans f)

end IU13B1.Digit
