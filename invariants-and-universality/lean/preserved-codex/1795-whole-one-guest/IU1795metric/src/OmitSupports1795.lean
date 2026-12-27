import SumCuts1795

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

variable {I Z r₀ T S₀ F₀ : S.{u}} {D₁ : DomainsOn V O Θ K}
  {k : ℕ} {l : Digit.{u} k → S.{u}}

variable (L : Rules c W N) {x₀ y₀ : S.{u}} {s₀ : Finset (Site W)}
variable {E : Digit.{u} k → Site W}
open scoped Classical

variable {F : Type} [AddCommGroup F] [DecidableEq F] [One F] [Fintype F]
  {o δ Z₁ ν : S.{u}}

theorem noFailure (ne : (1 : F) ≠ 0) (unit : (1 : AddGroupNorm F) 1 = 1)
    (q : Space V W N F U₀ E₀ P₀ A₀ D₀ I₀)
    (law : L.good = Bundle O Θ V bank) (b : TableBank H C N Θ J I Z r₀ bank)
    (idx : Cells D₁ I W) (dist : Distance L F U₀ P₀ Z₁ δ)
    (gauge : Images.Gauge V (tuple U₀ (N.tick 0) A₀ I₀ o Z₁ δ) δ Z₁ ν)
    (j : ℕ) : ¬FailedRow (1 : AddGroupNorm F) 4 V N Θ Rl bank E₀ ν
      (tuple U₀ (N.tick 0) A₀ I₀ o Z₁ δ) j := by
  rintro ⟨_,_,_,_,edge,_,_,sl,_,hx,_,_,ty,_,row,_,hw,_,hx',sum,t,value,i,_,bad⟩
  have cut := (gauge.graph.2 _ hx' _ (typed gauge.graph.1 value).2).mp value
  have r := rowTest L ne unit q law b idx sl edge hw hx row ty dist sum cut
  exact bad (by simpa only [dyad,Nat.cast_one] using r.test 1 i)

def Omitted (V : S.{u}) (N : Clock O) (T : S.{u}) (g : Weight.Raw.{u}) :=
  ∀ t ∈ T, ∀ d : Weight.Raw, t.Equiv d.code → d.Sound V → d.Alternative V N →
    ∀ E, ¬Images.TopEmbedding V g d E

variable {clk : Clock (segment M ℵ₀)} {code : ResultCode M V κ Rl}
  {axes : DomainsOn V (segment M ℵ₀) Θ (segment M κ)} {mapping base test : S.{u}}

theorem noListedMap {q : ℕ} (hq : q.Prime) [NeZero q]
    (R : Rules c W clk) (law : R.good = Bundle (segment M ℵ₀) Θ V bank)
    (b : TableBank H code clk Θ J I Z r₀ bank)
    (idx : Cells axes I W) (emb : EmbeddingTest code H clk Θ T J mapping base Y test bank W)
    (space : Space V W clk (ZMod q) U₀ E₀ P₀ A₀ D₀ I₀)
    (dist : Distance R (ZMod q) U₀ P₀ Z₁ δ)
    (metric : Images.MetricGuest V clk (tuple U₀ (clk.tick 0) A₀ I₀ o Z₁ δ) δ Z₁) :
    Omitted V clk T (tuple U₀ (clk.tick 0) A₀ I₀ o Z₁ δ) := by
  have : Fact (1 < q) := ⟨hq.one_lt⟩
  intro t ht d e s alt E h
  obtain ⟨_,_,_,_,_,_,_,u⟩ := emb t ht d e s alt
  obtain ⟨ν,gauge,_,_,j,_,w⟩ := u _ _ _ E metric h
  have assignment : Assignment V W E₀ (tuple U₀ (clk.tick 0) A₀ I₀ o Z₁ δ) :=
    ⟨space.2.2.2.2.1,space.2.2.2.2.2.1.1⟩
  exact noFailure R one_ne_zero (primeUnit hq) space law b idx dist gauge j
    ((w _ assignment 4 (by norm_num)).2 q hq)

end IU1795.Ordinary.Fourth
end
