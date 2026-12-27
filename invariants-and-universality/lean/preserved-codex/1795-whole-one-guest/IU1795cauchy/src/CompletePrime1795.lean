import CompletionGuest1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Cauchy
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

variable {U P A₁ I δ Z e o Q X : S.{u}} {α : Type (u+2)} [NormedAddCommGroup α]
open Filter Topology

variable {clk : Clock (segment M ℵ₀)} {code : ResultCode M V κ Rl}
  {axes : DomainsOn V (segment M ℵ₀) Θ (segment M κ)} {mapping base test : S.{u}}

theorem primeFinish {q : ℕ} (hq : q.Prime) [NeZero q]
    (R : Rules c W clk) (law : R.good = Bundle (segment M ℵ₀) Θ V bank)
    (b : TableBank H code clk Θ J I Z r bank)
    (idx : Cells axes I W) (emb : EmbeddingTest code H clk Θ t J mapping base Y test bank W)
    (space : Space V W clk (ZMod q) U₀ E₀ P₀ A₀ D₀ I₀)
    (dist : Distance R (ZMod q) U₀ P₀ X δ)
    (choice : InternalChoice V) (order : OrderCode V clk Q) :
    ∃ o, Images.MetricGuest V clk (tuple U₀ (clk.tick 0) A₀ I₀ o X δ) δ X ∧
      Completed V clk t q (tuple U₀ (clk.tick 0) A₀ I₀ o X δ) := by
  obtain ⟨p,_⟩ := evaluateSpace R space dist
  let : NormedAddCommGroup (Site W →₀ ZMod q) :=
    (packingNorm (F := ZMod q) R).toNormedAddCommGroup
  let p₀ : Evaluation V clk U₀ P₀ (clk.tick 0) A₀ I₀ X δ
      (normAddGroupNorm (Site W →₀ ZMod q)) := p
  have kill (a) (_ha : a ∈ U₀) : q • p₀.val a = 0 := by
    ext i
    rw [Finsupp.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul,Finsupp.zero_apply]
  obtain ⟨o,top⟩ := topology (ambient p₀) c
  have metric := metricGuest (ambient p₀) c top
  have om := noListedMap hq R law b idx emb space dist metric
  exact ⟨o,metric,finish (ambient p₀) c choice order top om q (killedAmbient p₀ kill)⟩

end IU1795.Ordinary.Cauchy
end
