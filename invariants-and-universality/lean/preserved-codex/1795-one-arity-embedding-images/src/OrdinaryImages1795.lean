import OneTable1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Images
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {P A E F D₀ Z δ ν h i k t x y z w b a f β table : S.{u}}
  {g d : Raw.{u}} {H : Hosts V} {N : Clock O}

/-- A single specified finite arity. The original test graph, order and
missed table are kept, with the comparison for each listed embedding. -/
def AtArity (M : Hull.{u}) (V : S.{u}) (κ θ : Cardinal.{u}) (n : ℕ) :=
  ∃ Rl ∈ V, FullSubsets V (segment M ℵ₀) Rl ∧ SetBijection V (segment M κ) Rl ∧
    ∃ C : ResultCode M V κ Rl, ∀ clock : Clock (segment M ℵ₀), ∀ T,
      Family V clock (segment M κ) T → shorter V T (segment M (2 ^ κ)) →
      ∃ J ∈ segment M (2 ^ κ), ∃ mapping L Y, Prepared V clock (segment M κ) T J mapping L Y ∧
      ∃ H : Hosts V, Normalized C J L Y H ∧ ∃ f, H.testGraph C J f ∧ cofinalTests C H J L Y f ∧
      ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I)
        (X : I → Type u) (v : View M X κ), Fintype.card I = n ∧ Ground X κ θ ∧
        (∀ i, axisSet M (X i) ∈ base M) ∧ v.reals = Rl ∧ DomainsIn V θ v ∧
        ∀ p : Fin n ≃ I, ∃ W table, H.Miss C (orderKeys M p) v J W table ∧
          excludes C H J L Y f table X p ∧ Comparison C H clock T J mapping L Y f table X p

theorem fromWeight {n : ℕ} (r : WeightResult M V κ θ) (hn : 2 ≤ n) :
    AtArity M V κ θ n := by
  obtain ⟨B,hb,G,m,c⟩ := r.prior.prior.donor.frame
  obtain ⟨Rl,hr,hp,bij,C,all⟩ := r.ordinary
  refine ⟨Rl,hr,hp,bij,C,fun clock T family short => ?_⟩
  obtain ⟨J,hj,mapping,L,Y,prep,H,norm,f,test,cof,choose⟩ := all clock T family short
  obtain ⟨I,hi,nt,X,v,card,ground,axes,reals,dom,orders⟩ := choose n hn
  refine ⟨J,hj,mapping,L,Y,prep,H,norm,f,test,cof,I,hi,nt,X,v,card,ground,axes,reals,dom,
    fun p => ?_⟩
  obtain ⟨W,table,miss,exclude⟩ := orders p
  exact ⟨W,table,miss,exclude,oneTable c prep norm cof dom exclude⟩

variable {Poset : Type u} [Preorder Poset] {e : Presentation Poset B} {flag : Bool}

/-- Specialize the published WeightBySets branch to one arity, retaining
the ordinary generic set, its exact universe and the original continuum guard. -/
theorem ordinary_embedding_images_17_9_5 {n : ℕ} (hn : 2 ≤ n)
    (r : WeightBySets e κ θ flag) :
    ∀ᶠ M in club, (M.Countable → ∃ g, GenericSet M Poset g) ∧
      ∀ g, GenericSet M Poset g → Bridge e κ θ M g ∧
        (flag = true → HasContinuum M (U M Poset g) κ ∧ SetInitial (U M Poset g) (segment M θ)) ∧
        (flag = true ∨ HasContinuum M (U M Poset g) κ →
          WeightResult M (U M Poset g) κ θ ∧ AtArity M (U M Poset g) κ θ n) := by
  unfold WeightBySets at r
  filter_upwards [r] with M hm
  refine ⟨hm.1,fun g hg => ?_⟩
  obtain ⟨br,hc,w⟩ := hm.2 g hg
  exact ⟨br,hc,fun u => ⟨w u,fromWeight (w u) hn⟩⟩

end IU1795.Ordinary.Images
end
