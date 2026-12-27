import CompletePrime1795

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

def CompleteGroups (V : S.{u}) (M : Hull.{u}) (κ : Cardinal.{u}) :=
  ∀ N : Clock (segment M ℵ₀), ∀ T, Family V N (segment M κ) T →
    shorter V T (segment M (2 ^ κ)) → ∀ n : ℕ, ∀ hn : n.Prime,
      letI : NeZero n := ⟨hn.ne_zero⟩
      ∃ W U E P A D I o Z δ, CodeSpace V W N (ZMod n) U E P A D I ∧
        Images.MetricGuest V N (tuple U (N.tick 0) A I o Z δ) δ Z ∧
        Completed V N T n (tuple U (N.tick 0) A I o Z δ)

theorem completeGroups (choice : InternalChoice V) (h : FiniteSupports c)
    (ord : ∀ N : Clock (segment M ℵ₀), ∃ Q, OrderCode V N Q) : CompleteGroups V M κ := by
  intro N T fam short n hn
  let : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨Q,hq⟩ := ord N
  obtain ⟨_,_,_,_,_,_,_,s⟩ := h
  obtain ⟨_,_,w⟩ := s N
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,b,W,idx,emb,R,law,pr⟩ := w T fam short
  obtain ⟨U,E,P,A,D,I,Z,δ,_,space,dist,_⟩ := pr n hn
  obtain ⟨o,guest,g⟩ := primeFinish hn R law b idx emb space dist choice hq
  exact ⟨W,U,E,P,A,D,I,o,Z,δ,space,guest,g⟩

variable {Pos : Type u} [Preorder Pos] {e₀ : Presentation Pos B} {flag : Bool}

def CompleteBySets (e₀ : Presentation Pos B) (κ θ : Cardinal.{u}) (flag : Bool) :=
  ∀ᶠ M in club, (M.Countable → ∃ g, GenericSet M Pos g) ∧
    ∀ g, GenericSet M Pos g → Bridge e₀ κ θ M g ∧
      (flag = true → HasContinuum M (IU1794.Extension.Internal.Ordinary.U M Pos g) κ ∧ SetInitial (IU1794.Extension.Internal.Ordinary.U M Pos g) (segment M θ)) ∧
      (flag = true ∨ HasContinuum M (IU1794.Extension.Internal.Ordinary.U M Pos g) κ →
        WeightResult M (IU1794.Extension.Internal.Ordinary.U M Pos g) κ θ ∧
          ∃ F : FilterOn M Pos, (IU1794.Extension.Internal.Ordinary.U M Pos g).Equiv (extension F) ∧
            ∃ G : Generic M B, ∃ m : Interpretation G κ θ, Link e₀ F m ∧
              ∃ c : Frame (IU1794.Extension.Internal.Ordinary.U M Pos g) m, FiniteSupports c ∧ CompleteGroups (IU1794.Extension.Internal.Ordinary.U M Pos g) M κ)

theorem bySets (h : SupportsBySets e₀ κ θ flag) : CompleteBySets e₀ κ θ flag := by
  unfold SupportsBySets at h
  unfold CompleteBySets
  filter_upwards [h,radiusClub e₀ κ θ] with M w rad
  refine ⟨w.1,fun g hg => ?_⟩
  obtain ⟨b,co,r⟩ := w.2 _ hg
  refine ⟨b,co,fun guard => ?_⟩
  obtain ⟨wr,F,same,G,m,l,c,u⟩ := r guard
  exact ⟨wr,F,same,G,m,l,c,u,completeGroups wr.choice u (fun N =>
    rad F G m l _ same N (ordinalDown wr.prior.prior.donor.minimum.omega))⟩

end IU1795.Ordinary.Cauchy
end
