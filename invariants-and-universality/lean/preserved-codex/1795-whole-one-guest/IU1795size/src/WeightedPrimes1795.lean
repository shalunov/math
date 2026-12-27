import IndexedWeight1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Size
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

def PrimeGuest (V : S.{u}) (N : Clock O) (Θ T : S.{u}) (n : ℕ) :=
  ∃ X e a i o Z δ,
    Images.MetricGuest V N (tuple X e a i o Z δ) δ Z ∧
    InternallyComplete V N X δ Z ∧ Killed (tuple X e a i o Z δ) n ∧
    SmallWeight V o Θ ∧ Omitted V N T (tuple X e a i o Z δ)

variable {clk : Clock (segment M ℵ₀)}
  {axes : DomainsOn V (segment M ℵ₀) (segment M θ) K} {R₀ : S.{u}}

theorem weigh (c : Frame V m) (wr : WeightResult M V κ θ)
    (laws : Laws M θ) (reg : Register M V θ (labels θ) R₀)
    (idx : Cells axes I W) {n : ℕ} [NeZero n]
    (space : CodeSpace V W clk (ZMod n) U₀ E₀ P₀ A₀ D₀ I₀)
    (g : Completed V clk t n (tuple U₀ (clk.tick 0) A₀ I₀ o Z δ)) :
    PrimeGuest V clk (segment M θ) t n := by
  obtain ⟨X,e,a,i,o',Z',δ',f,metric,complete,kill,emb,dense,omit₀⟩ := g
  have m₀ := wr.prior.prior.donor
  have down := ordinalDown m₀.minimum.omega
  have codes (x) (hx : x ∈ U₀) (j) (hj : j ∈ segment M ℵ₀) :=
    laws.eight _ _ (vectorRep laws down idx (((space.2.1 _).mp hx).2)) (ordRep hj)
  have weight := small metric reg c wr.choice (m₀.cardinals _ (by simp))
    (m₀.cardinals _ (by simp)) space.1 emb.inside emb.inj.1 dense codes
  exact ⟨X,e,a,i,o',Z',δ',metric,complete,kill,weight,omit₀⟩

def AllPrimes (M : Hull.{u}) (V : S.{u}) (κ θ : Cardinal.{u}) :=
  ∀ N : Clock (segment M ℵ₀), ∀ T, Family V N (segment M κ) T →
    shorter V T (segment M (2 ^ κ)) → PrimeGuest V N (segment M θ) T 2 ∧
      ∀ n : ℕ, n.Prime → PrimeGuest V N (segment M θ) T n

theorem allPrimes (wr : WeightResult M V κ θ) (h : FiniteSupports c)
    (ord : ∀ N : Clock (segment M ℵ₀), ∃ Q, OrderCode V N Q)
    (laws : Laws M θ) (reg : Register M V θ (labels θ) R₀) : AllPrimes M V κ θ := by
  intro N T fam short
  obtain ⟨Q,hq⟩ := ord N
  obtain ⟨_,_,_,_,_,_,_,s⟩ := h
  obtain ⟨_,_,w⟩ := s N
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,b,_,idx,emb,R,law,pr⟩ := w T fam short
  have eachPrime (n : ℕ) (hn : n.Prime) : PrimeGuest V N (segment M θ) T n := by
    let : NeZero n := ⟨hn.ne_zero⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,space,dist,_⟩ := pr n hn
    obtain ⟨_,_,g⟩ := primeFinish hn R law b idx emb space dist wr.choice hq
    exact weigh c wr laws reg idx space g
  exact ⟨eachPrime 2 Nat.prime_two,eachPrime⟩

end IU1795.Ordinary.Size
end
