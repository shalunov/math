import UnitSpikes1795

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

def WithObstruction (M : Hull.{u}) (V : S.{u}) (κ θ : Cardinal.{u}) :=
  Nonempty (Clock (segment M ℵ₀)) ∧
  ∃ D₀ : DomainsOn V (segment M ℵ₀) (segment M θ) (segment M κ),
    ∃ Rl ∈ V, FullSubsets V (segment M ℵ₀) Rl ∧ SetBijection V (segment M κ) Rl ∧
      ∃ C : ResultCode M V κ Rl, ∀ N : Clock (segment M ℵ₀), ∀ T,
        Family V N (segment M κ) T → shorter V T (segment M (2 ^ κ)) →
        ∃ J ∈ segment M (2 ^ κ), ∃ E L Y, Prepared V N (segment M κ) T J E L Y ∧
          ∃ H : Hosts V, Normalized C J L Y H ∧ ∃ test, H.testGraph C J test ∧
            cofinalTests C H J L Y test ∧
            ∃ I Z r bank, TableBank H C N (segment M θ) J I Z r bank ∧
              (∀ n ∈ I, ∃ s f, Slice V n (segment M θ) s f ∧
                (∀ a, a ∈ s ↔ pairSet n a ∈ D₀.sites) ∧ (∀ a, a ∈ f ↔ pairSet n a ∈ D₀.faces)) ∧
              ∃ W, Cells D₀ I W ∧ Storage V (segment M ℵ₀) W ∧
                EmbeddingTest C H N (segment M θ) T J E L Y test bank W

theorem withObstruction (wr : WeightResult M V κ θ) (all : WithBank M V κ θ) :
    WithObstruction M V κ θ := by
  have donor := wr.prior.prior.donor
  obtain ⟨B,hb,G,m,c⟩ := donor.frame
  obtain ⟨clock,D₀,Rl,hr,u,b,C,prep⟩ := all
  refine ⟨clock,D₀,_,hr,u,b,C,fun N T h small => ?_⟩
  obtain ⟨J,hj,E,L,Y,q,H,norm,f,hf,cof,I,Z,r,bank,s,sl⟩ := prep N T h small
  obtain ⟨W,idx⟩ := cells c C.omega D₀ s.candidates.indices
  have inside := c.down (donor.cardinals _ (by simp)) hj
  exact ⟨_,hj,E,L,Y,q,H,norm,f,hf,cof,I,Z,r,bank,s,sl,W,idx,
    storage N c C.omega (ordinalDown donor.minimum.omega) idx.inside,
    rosterTest c donor.minimum (donor.cardinals _ (by simp)) s idx inside q norm hf cof⟩

variable {P : Type u} [Preorder P] {e : Presentation P B} {flag : Bool}

def ObstructionBySets (e : Presentation P B) (κ θ : Cardinal.{u}) (flag : Bool) :=
  ∀ᶠ M in club, (M.Countable → ∃ g, GenericSet M P g) ∧
    ∀ g, GenericSet M P g → Bridge e κ θ M g ∧
      (flag = true → HasContinuum M (U M P g) κ ∧ SetInitial (U M P g) (segment M θ)) ∧
      (flag = true ∨ HasContinuum M (U M P g) κ →
        WeightResult M (U M P g) κ θ ∧ SharedAxes M (U M P g) κ θ ∧
        WithObstruction M (U M P g) κ θ)

theorem obstructionBySets (r : BanksBySets e κ θ flag) : ObstructionBySets e κ θ flag := by
  unfold BanksBySets at r
  unfold ObstructionBySets
  filter_upwards [r] with M h
  refine ⟨h.1,fun g hg => ?_⟩
  obtain ⟨b,f,s⟩ := h.2 g hg
  refine ⟨b,f,fun guard => ?_⟩
  obtain ⟨wr,a,t⟩ := s guard
  exact ⟨wr,a,withObstruction wr t⟩

end IU1795.Ordinary.Transport
end
