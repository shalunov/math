import IU13BSparseRejectIff
import IU13BSparseDeviation

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}

open Cross InternalTree InternalTree.Reading InternalTree.SyntaxAll
variable (L : Presentation P) {yes : Bool} {θ : Formula}

open IU13B.ModelBT IU13B.ModelBT.Wadge TraceName

variable {O : IU11121.Forcing.Order M.toSets} (B₀ : Presentation O)
  {p' f' U' r' : M.obj}

def Divided (L : Presentation P) (B₀ : Presentation O) (p f r p' f' r' : M.obj) :=
  ∃ x y, real M x ∧ real M y ∧ ∃ t, Refines O t p' ∧
    ∀ {G Z}, ∀ (g : Generic P G) (z : Generic O Z), p ∈ G → t ∈ Z →
      (extension B₀ z).atPair (z.name f') (check B₀ z x) (check B₀ z y) ∧
      ((extension L g).atPair (g.name f) (check L g x) (check L g y) →
        ∀ (N : ZFCModel.{0}) (e : Inclusion M N)
          (j : Inclusion (extension L g) N) (k : Inclusion (extension B₀ z) N),
          (∀ a, j.j (check L g a) = e.j a) →
          (∀ a, k.j (check B₀ z a) = e.j a) →
          Difference N (j.j (g.name r)) (k.j (z.name r')))

theorem divide (pair : Pairing M h)
    (ev : Evaluator L h M.empty (M.succ M.one) M.empty U)
    (ev' : Evaluator B₀ h M.empty (M.succ M.one) M.empty U')
    (a : Reliable L h p r) (c : Reliable B₀ h p' r')
    (tr : Short.Trace L A f U r p) (u : Reject B₀ A f' U' p' r') :
    Divided L B₀ p f r p' f' r' := by
  obtain ⟨x,y,hx,hy,t,b,d⟩ := u
  refine ⟨x,y,hx,hy,t,b,?_⟩
  intro G Z g z i l
  obtain ⟨k,n⟩ := d z l
  refine ⟨k,?_⟩
  intro m N e j k₀ l₀ v
  have h₁ := a.2 g i
  have h₂ := c.2 z (z.weaker _ l _ b)
  have big := value_in L g pair ev h₁ hx e j l₀
  have small := value_in B₀ z pair ev' h₂ hx e k₀ v
  apply differs (real_image j h₁.1) (real_image k₀ h₂.1)
  intro eq
  rw [eq] at big
  exact n (small.trans (big.symm.trans (tr G g i x y hx hy m)))

end IU13B1.Sparse
