import BankRelation1795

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

variable {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}
variable {n S₀ F₀ f g a b i j : S.{u}} {k : ℕ} {p : Fin k ≃ I}
variable {N₀ : Clock (segment M ℵ₀)} {code : ResultCode M V κ Rl}
  {ord W r Z τ T table F h : S.{u}}
  {D₀ : DomainsOn V (segment M ℵ₀) (segment M θ) (segment M κ)}

variable {A₀ Z₀ R₀ bank : S.{u}}

theorem totalRows (c : Frame V m) (wr : WeightResult M V κ θ) (all : SharedAxes M V κ θ)
    (D₀ : DomainsOn V (segment M ℵ₀) (segment M θ) (segment M κ))
    (hj : J ∈ segment M (2 ^ κ))
    (q : Candidates H code N₀ (segment M θ) J A₀ Z₀ R₀) :
    ∀ n ∈ A₀, ∃ T ∈ Z₀, pairSet n T ∈ R₀ := by
  intro n hn
  have u := (q.arities _).mp hn
  obtain ⟨_,_,sl,_⟩ := slices c D₀ code.omega (ordinalDown wr.prior.prior.donor.minimum.omega) u.1
  obtain ⟨T,ht,v⟩ := everyArity c wr all D₀ H code N₀ hj u.1 u.2 sl
  have e := (q.read n T).mpr ⟨u,ht,(omitsIff c sl).mpr v⟩
  exact ⟨_,((memberPair q.rows).mp e).2.1,e⟩

structure TableBank (H : Hosts V) (C : Coding V O K Rl) (N : Clock O)
    (Θ J A₀ Z₀ R₀ bank : S.{u}) : Prop where
  candidates : Candidates H C N Θ J A₀ Z₀ R₀
  total : ∀ n ∈ A₀, ∃ T ∈ Z₀, pairSet n T ∈ R₀
  inside : bank ∈ V
  fn : SetFunction A₀ Z₀ bank
  selected : bank ⊆ R₀
  index : ∀ n, (∃ T, pairSet n T ∈ bank) ↔ Large N n
  missed : ∀ n T, pairSet n T ∈ bank → ∀ s f, Slice V n Θ s f → Missed H C N n Θ s f J T

theorem selectBank (c : Frame V m) (ac : InternalChoice V)
    (q : Candidates H C N Θ J A₀ Z₀ R₀)
    (total : ∀ n ∈ A₀, ∃ T ∈ Z₀, pairSet n T ∈ R₀) :
    ∃ bank, TableBank H C N Θ J A₀ Z₀ R₀ bank := by
  obtain ⟨b,hb,fn,sub⟩ := ac q.indices q.tables q.inside q.rows.1 total
  refine ⟨b,q,total,hb,fn,sub,?_,?_⟩
  · intro n
    rw [← q.arities]
    refine ⟨fun ⟨_,h⟩ => (typed fn h).1,fun h => ?_⟩
    obtain ⟨_,_,u⟩ := (fn.2 _ h).1
    exact ⟨_,u⟩
  intro n T edge _ _ sl
  exact (omitsIff c sl).mp ((q.read _ _).mp (PSet.subset_iff.mp sub edge)).2.2

theorem internal_table_bank (c : Frame V m) (wr : WeightResult M V κ θ)
    (all : SharedAxes M V κ θ) (D₀ : DomainsOn V (segment M ℵ₀) (segment M θ) (segment M κ))
    (H : Hosts V) (code : ResultCode M V κ Rl) (N₀ : Clock (segment M ℵ₀))
    (hj : J ∈ segment M (2 ^ κ)) :
    ∃ I Z r bank, TableBank H code N₀ (segment M θ) J I Z r bank := by
  have donor := wr.prior.prior.donor
  have hi := c.down (donor.cardinals _ (by simp)) hj
  obtain ⟨I,Z,r,q⟩ := candidates c D₀ (ordinalDown donor.minimum.omega)
    (donor.cardinals _ (by simp)) hi H code N₀
  exact ⟨I,Z,r,selectBank c wr.choice q (totalRows c wr all D₀ hj q)⟩

end IU1795.Ordinary.Transport
end
