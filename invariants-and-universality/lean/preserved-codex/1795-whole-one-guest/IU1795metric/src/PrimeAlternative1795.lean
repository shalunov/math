import OmitSupports1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Fourth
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

def Primes (L : Rules c W N) (T : S.{u}) :=
  ∀ q : ℕ, ∀ hq : q.Prime,
    letI : NeZero q := ⟨hq.ne_zero⟩
    ∃ U₀ E₀ P₀ A₀ D₀ I₀ Z δ o, Space V W N (ZMod q) U₀ E₀ P₀ A₀ D₀ I₀ ∧
      Distance L (ZMod q) U₀ P₀ Z δ ∧
      Images.MetricGuest V N (tuple U₀ (N.tick 0) A₀ I₀ o Z δ) δ Z ∧
      Omitted V N T (tuple U₀ (N.tick 0) A₀ I₀ o Z δ)

def FiniteSupports (c : Frame V m) :=
  Nonempty (Clock (segment M ℵ₀)) ∧
  ∃ axes : DomainsOn V (segment M ℵ₀) (segment M θ) (segment M κ),
    ∃ Rl ∈ V, FullSubsets V (segment M ℵ₀) Rl ∧ SetBijection V (segment M κ) Rl ∧
      ∃ C : ResultCode M V κ Rl, ∀ N : Clock (segment M ℵ₀), ∃ Q, Prices V N Q ∧
        ∀ T, Family V N (segment M κ) T → shorter V T (segment M (2 ^ κ)) →
          ∃ J ∈ segment M (2 ^ κ), ∃ E L Y, Prepared V N (segment M κ) T J E L Y ∧
            ∃ H : Hosts V, Normalized C J L Y H ∧ ∃ test, H.testGraph C J test ∧
              cofinalTests C H J L Y test ∧
              ∃ I Z r bank, TableBank H C N (segment M θ) J I Z r bank ∧
                ∃ W, Cells axes I W ∧ EmbeddingTest C H N (segment M θ) T J E L Y test bank W ∧
                  ∃ R : Rules c W N, R.good = Bundle (segment M ℵ₀) (segment M θ) V bank ∧ Primes R T

theorem supports (c : Frame V m) (wr : WeightResult M V κ θ)
    (h : WithObstruction M V κ θ) (ps : PrimeSpaces V (segment M ℵ₀))
    (prices : ∀ N : Clock (segment M ℵ₀), ∃ Q, Prices V N Q) : FiniteSupports c := by
  have m₀ := wr.prior.prior.donor
  obtain ⟨clock,axes,Rl,hr,hp,bij,C,s⟩ := h
  refine ⟨clock,axes,_,hr,hp,bij,C,fun N => ?_⟩
  obtain ⟨Q,quote⟩ := prices N
  refine ⟨Q,quote,fun T h small => ?_⟩
  obtain ⟨J,hj,E,L,Y,r,H,u,f,t,cof,I,Z,z,bank,b,_,W,idx,_,emb⟩ := s N T h small
  obtain ⟨R,law⟩ := rulesOfBank c C.omega (ordinalDown m₀.minimum.omega)
    (m₀.cardinals _ (by simp)) b idx
  refine ⟨_,hj,E,L,Y,r,H,u,f,t,cof,I,Z,z,bank,b,W,idx,emb,R,law,fun q hq => ?_⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨a,e,p,add,sub₀,inv,g⟩ := ps N W idx.inside q hq
  obtain ⟨Z,δ,o,d,metric⟩ := primeMetric R g quote
  exact ⟨a,e,p,add,sub₀,inv,Z,δ,o,g,d,metric,noListedMap hq R law b idx emb g d metric⟩

variable {P : Type u} [Preorder P] {e : Presentation P B} {flag : Bool}

def SupportsBySets (e : Presentation P B) (κ θ : Cardinal.{u}) (flag : Bool) :=
  ∀ᶠ M in club, (M.Countable → ∃ g, GenericSet M P g) ∧
    ∀ g, GenericSet M P g → Bridge e κ θ M g ∧
      (flag = true → HasContinuum M (U M P g) κ ∧ SetInitial (U M P g) (segment M θ)) ∧
      (flag = true ∨ HasContinuum M (U M P g) κ →
        WeightResult M (U M P g) κ θ ∧
          ∃ F : FilterOn M P, (U M P g).Equiv (extension F) ∧
            ∃ G : Generic M B, ∃ m : Interpretation G κ θ, Link e F m ∧
              ∃ c : Frame (U M P g) m, FiniteSupports c)

theorem supportsBySets (old : CoresBySets e κ θ flag) : SupportsBySets e κ θ flag := by
  unfold CoresBySets at old
  unfold SupportsBySets
  filter_upwards [old,priceClub e κ θ,closedOps (B := B)] with M h prices cl
  refine ⟨h.1,fun g hg => ?_⟩
  obtain ⟨br,hc,s⟩ := h.2 g hg
  refine ⟨br,hc,fun guard => ?_⟩
  obtain ⟨wr,_,r,ps⟩ := s guard
  obtain ⟨F,_,ev,same,_⟩ := br.same
  obtain ⟨G,m,l⟩ := ev.witness
  have c : Frame (U M P g) m := ⟨same.trans l.same,cl⟩
  exact ⟨wr,F,same,G,m,l,c,supports c wr r ps (fun N =>
    prices F G m l _ same N (ordinalDown wr.prior.prior.donor.minimum.omega))⟩

end IU1795.Ordinary.Fourth
end
