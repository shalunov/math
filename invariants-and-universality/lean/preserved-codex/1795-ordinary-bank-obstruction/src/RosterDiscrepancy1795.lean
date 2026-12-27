import EnergyDiscrepancy1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {n S₀ F₀ A₀ Z₀ R₀ bank T t x₀ y₀ b a U₀ W W₀ E δ ν β h f F P₀ : S.{u}}
  {k : ℕ} {D₀ : DomainsOn V O Θ K}
variable {N₀ : Clock (segment M ℵ₀)} {code : ResultCode M V κ Rl}
  {e outer Z i test : S.{u}}
open IU1795.Ordinary.Images
variable {g d : Weight.Raw.{u}} {j : ℕ}
  {D₁ : DomainsOn V (segment M ℵ₀) (segment M θ) (segment M κ)}

def FailedRow {R : Type} [AddCommGroup R] [One R] (norm : AddGroupNorm R)
    (p : ℝ) (V : S.{u}) (N : Clock O) (Θ Rl bank W₀ ν : S.{u})
    (g : Weight.Raw.{u}) (j : ℕ) :=
  ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ^ (1/p - 1/2) < 1 / 2^j ∧
    ∃ T, pairSet (N.tick k) T ∈ bank ∧ ∃ s f, Slice V (N.tick k) Θ s f ∧
      Discrepancy norm p V N Θ Rl s f T W₀ ν g j k

def EmbeddingTest (code : ResultCode M V κ Rl) (H : Hosts V)
    (N₀ : Clock (segment M ℵ₀)) (Θ T J mapping L Y test bank W : S.{u}) :=
  ∀ t ∈ T, ∀ d : Weight.Raw, t.Equiv d.code → d.Sound V → d.Alternative V N₀ →
    ∃ h ∈ J, pairSet h t ∈ mapping ∧ ∃ β ∈ V,
      Normalize.Entry V (segment M κ) L Y h (d.indexed (segment M κ) β) ∧
      Reads H h (d.indexed (segment M κ) β) ∧
      ∀ (g : Weight.Raw) (δ Z E : S.{u}), MetricGuest V N₀ g δ Z → TopEmbedding V g d E →
        ∃ ν, Gauge V g δ Z ν ∧ ∃ i b j, Window code H N₀ d h test E ν Z i b j ∧
        ∀ W₀, Assignment V W W₀ g → ∀ p : ℝ, 2 < p →
          FailedRow (normAddGroupNorm ℝ) p V N₀ Θ Rl bank W₀ ν g j ∧
          ∀ q : ℕ, q.Prime → FailedRow (1 : AddGroupNorm (ZMod q)) p V N₀ Θ Rl bank W₀ ν g j

theorem rosterTest {mapping : S.{u}} (c : Frame V m)
    (mi : Minimum M V κ θ) (ht : segment M θ ∈ V)
    (banked : TableBank H code N₀ (segment M θ) J A₀ Z₀ R₀ bank)
    (idx : Cells D₁ A₀ W) (hj : J ∈ V)
    (prep : Prepared V N₀ (segment M κ) T J mapping L Y)
    (norm : Normalized code J L Y H)
    (tests : H.testGraph code J test) (cof : cofinalTests code H J L Y test) :
    EmbeddingTest code H N₀ (segment M θ) T J mapping L Y test bank W := by
  intro t u d e hd alt
  obtain ⟨h,hh,mapped,_,_,_,_,β,hβ,_,_,entry,_⟩ := prep.includes t u d e hd alt
  refine ⟨h,hh,mapped,β,hβ,entry,(norm.hosts h hh _ entry).1,?_⟩
  intro g δ Z E s q
  obtain ⟨ν,wt⟩ := makeGauge c s
  obtain ⟨i,b,j,win⟩ := selectTest c s wt q cof hh entry
  refine ⟨ν,wt,i,b,j,win,fun W₀ basis p hp => ⟨?_,?_⟩⟩
  · exact afterTest (normAddGroupNorm ℝ) (show ‖(1 : ℝ)‖ = 1 from norm_one)
      p hp c mi ht banked idx hj hh norm entry tests s.toAdditiveGuest q.toHom wt win basis
  exact fun _ hq => afterTest _ (primeUnit hq)
    p hp c mi ht banked idx hj hh norm entry tests s.toAdditiveGuest q.toHom wt win basis

end IU1795.Ordinary.Transport
end
