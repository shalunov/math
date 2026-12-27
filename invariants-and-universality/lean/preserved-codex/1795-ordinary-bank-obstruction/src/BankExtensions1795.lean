import InternalTableBank1795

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

def WithBank (M : Hull.{u}) (V : S.{u}) (κ θ : Cardinal.{u}) :=
  Nonempty (Clock (segment M ℵ₀)) ∧
  ∃ D₀ : DomainsOn V (segment M ℵ₀) (segment M θ) (segment M κ),
    ∃ Rl ∈ V, FullSubsets V (segment M ℵ₀) Rl ∧ SetBijection V (segment M κ) Rl ∧
      ∃ C : ResultCode M V κ Rl, ∀ N : Clock (segment M ℵ₀), ∀ T,
        Family V N (segment M κ) T → shorter V T (segment M (2 ^ κ)) →
        ∃ J ∈ segment M (2 ^ κ), ∃ E L Y, Prepared V N (segment M κ) T J E L Y ∧
          ∃ H : Hosts V, Normalized C J L Y H ∧ ∃ test, H.testGraph C J test ∧
            cofinalTests C H J L Y test ∧
            ∃ I Z r bank, TableBank H C N (segment M θ) J I Z r bank ∧
              ∀ n ∈ I, ∃ s f, Slice V n (segment M θ) s f ∧
                (∀ a, a ∈ s ↔ pairSet n a ∈ D₀.sites) ∧ (∀ a, a ∈ f ↔ pairSet n a ∈ D₀.faces)

theorem withBank (c : Frame V m) (wr : WeightResult M V κ θ) (all : SharedAxes M V κ θ) :
    WithBank M V κ θ := by
  have donor := wr.prior.prior.donor
  obtain ⟨Rl,hr,u,b,C,prep⟩ := wr.ordinary
  have down := ordinalDown donor.minimum.omega
  obtain ⟨D₀⟩ := canonicalDomains c C.omega (donor.cardinals θ (by simp)) C.kappa down
  refine ⟨clockOf donor.minimum,D₀,_,hr,u,b,C,fun N T h small => ?_⟩
  obtain ⟨J,hj,E,L,Y,q,H,norm,f,hf,cof,_⟩ := prep N T h small
  obtain ⟨I,Z,r,bank,s⟩ := internal_table_bank c wr all D₀ H C N hj
  exact ⟨_,hj,E,L,Y,q,H,norm,f,hf,cof,I,Z,r,bank,s,fun n hn =>
    slices c D₀ C.omega down ((s.candidates.arities _).mp hn).1⟩

variable {P : Type u} [Preorder P] {e : Presentation P B} {flag : Bool}

def BanksBySets (e : Presentation P B) (κ θ : Cardinal.{u}) (flag : Bool) :=
  ∀ᶠ M in club, (M.Countable → ∃ g, GenericSet M P g) ∧
    ∀ g, GenericSet M P g → Bridge e κ θ M g ∧
      (flag = true → HasContinuum M (U M P g) κ ∧ SetInitial (U M P g) (segment M θ)) ∧
      (flag = true ∨ HasContinuum M (U M P g) κ →
        WeightResult M (U M P g) κ θ ∧ SharedAxes M (U M P g) κ θ ∧ WithBank M (U M P g) κ θ)

theorem banksBySets (hk : ℵ₀ ≤ κ) (ht : IU1631.Result B κ) (hb : ℵ₀ ≤ θ)
    (names : Full.AllNames B κ θ) (h : WeightBySets e κ θ flag) : BanksBySets e κ θ flag := by
  unfold WeightBySets at h
  unfold BanksBySets
  filter_upwards [h,closedOps (B := B),enriched e hk ht hb names] with M old cl extra
  refine ⟨old.1,fun g hg => ?_⟩
  obtain ⟨br,hc,wr⟩ := old.2 g hg
  refine ⟨br,hc,fun guard => ?_⟩
  obtain ⟨F,_,ev,same,_,hits⟩ := br.same
  obtain ⟨G,m,l⟩ := ev.witness
  have c : Frame (U M P g) m := ⟨same.trans l.same,cl⟩
  have hit := hits.mp (guard.elim (fun a => (hc a).1) id)
  have all := sharedAxes c l same ev (extra F G m l ((l.proj _).mpr hit))
  exact ⟨wr guard,all,withBank c (wr guard) all⟩

end IU1795.Ordinary.Transport
end
