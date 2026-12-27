import FiniteClarkson1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Linear
open IU1795.Ordinary.Scalar
open IU1795.Ordinary.Size
open IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}}

variable {S₀ F₀ R₀ T₀ Z₀ δ₀ : S.{u}}

variable {L : Line V N X} {ops : Operations L} {R₁ : Rules c W N}
    {x₀ y₀ z₀ : Site W →₀ ℝ}

def FiniteModel (R₁ : Rules c W N) (ops : Operations L) :=
  ∃ U, ∃ D : Coordinates R₁ ops U, ∃ E ∈ V, Injection W U E ∧
    (∀ x, ∀ hx : x ∈ W, ∀ v, pairSet x v ∈ E → D.val v = Finsupp.single (pt hx) 1) ∧
    ∃ alg : Algebra D, ∀ p ∈ X, 2 < L.val p → ∀ a ∈ U, ∀ b ∈ U,
      ∃ l ∈ X, L.val l = (2 : ℝ)⁻¹ ∧
      ∃ d s i j, pairSet (pairSet a b) d ∈ alg.plus ∧ pairSet (pairSet a b) s ∈ alg.minus ∧
        pairSet (pairSet l d) i ∈ alg.times ∧ pairSet (pairSet l s) j ∈ alg.times ∧
        length R₁ (L.val p) (D.val i) ^ L.val p + length R₁ (L.val p) (D.val j) ^ L.val p ≤
          (length R₁ (L.val p) (D.val a) ^ L.val p + length R₁ (L.val p) (D.val b) ^ L.val p) / 2

theorem finiteModel (R₁ : Rules c W N) (ops : Operations L) : FiniteModel R₁ ops := by
  obtain ⟨U,D,E,hE,inj,r⟩ := coordinates R₁ ops
  obtain ⟨alg⟩ := algebra D
  exact ⟨_,D,_,hE,inj,r,alg,fun _ _ h _ ha _ hb => checkedPairs D alg h ha hb⟩

def OnBank (c : Frame V m) :=
  ∀ N : Clock (segment M ℵ₀), ∃ X, ∃ L : Line V N X, ∃ ops : Operations L,
    ∀ T, Family V N (segment M κ) T → shorter V T (segment M (2 ^ κ)) →
      ∃ Rl, ∃ code : ResultCode M V κ Rl, ∃ H : Hosts V,
      ∃ J E base Y test I Z r bank W, TableBank H code N (segment M θ) J I Z r bank ∧
        (∃ axes : DomainsOn V (segment M ℵ₀) (segment M θ) (segment M κ), Cells axes I W) ∧
        EmbeddingTest code H N (segment M θ) T J E base Y test bank W ∧
        ∃ R : Rules c W N, R.good = Bundle (segment M ℵ₀) (segment M θ) V bank ∧
          Primes R T ∧ FiniteModel R ops

theorem real_finite_spaces_17_9_5 (u : FiniteSupports c)
    (line : ∀ N : Clock (segment M ℵ₀), CodedLine V N) : OnBank c := by
  intro N
  obtain ⟨X,L,⟨ops⟩⟩ := line N
  refine ⟨_,L,ops,fun T fam short => ?_⟩
  obtain ⟨_,axes,Rl,_,_,_,code,t⟩ := u
  obtain ⟨_,_,w⟩ := t N
  obtain ⟨J,_,E,base,Y,_,H,_,test,_,_,I,Z,r,bank,b,W,idx,emb,R,h,pr⟩ := w T fam short
  exact ⟨_,code,H,J,E,base,Y,test,I,Z,r,bank,W,b,⟨axes,idx⟩,emb,R,h,pr,finiteModel R ops⟩

end IU1795.Ordinary.Linear
end
