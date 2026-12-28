import RiseDense
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open Cross
variable (σ₀ : Cross.Stage V P L T D₀ Q R a)
variable (h₀ : Generic (internalOrder σ₀.it.orderOn) G)
variable (W₀ : Stock (σ₀.world h₀)) (t₀ : DyadicTables T D₀ a σ₀.site (σ₀.before h₀) W₀)

local notation "I" => segment V G Q

def Local (V : ZFCModel.{0}) (R L a A q : V.obj) (G : Set V.obj) :=
  ∀ X, V.mem X A → DenseOn V R L X →
    ∀ r, V.mem r R → V.atPair L r q → (∃ y ∈ G, Bank13B2.Prefix V r a y) →
      ∃ x, V.mem x A ∧ V.mem x X ∧ Bank13B2.common V R L r x

variable {φ₀ : Formula}
include σ₀ h₀ t₀
theorem fiber_master (k : DescribesRequest φ₀) (c : Count V A)
    (ops : Agency V φ₀ σ₀.site.carrier σ₀.site.edges a R A)
    (hit : Reading.Hits V σ₀.site.carrier σ₀.site.edges A I) (st : Stems V σ₀.site.carrier A)
    (f : Fiber V a R I p u) (i : V.mem p A) (j : b ∈ I) :
    ∃ q v y, Fiber V a R I q v ∧ V.atPair L q p ∧ Bank13B2.Prefix V q a y ∧
      y ∈ I ∧ V.atPair L y b ∧ Local V R L a A q I := by
  let h := σ₀.before h₀
  obtain ⟨_,B,w⟩ := family_in σ₀.site h a R c
  obtain ⟨_,tn⟩ := sheets V a R A
  obtain ⟨U,_,s⟩ := tn R
  have z : (σ₀.world h₀).mem (h.name u) (h.name U) := by
    obtain ⟨r,m,l⟩ := f.2.2
    exact (points σ₀.site h s _).mpr ⟨_,_,_,⟨f.1,i,f.1,f.2.1,l⟩,m,rfl⟩
  obtain ⟨_,rel,all⟩ := local_fusion (sheet_valid σ₀ h₀ W₀ t₀ s) z B
  obtain ⟨v,l,rfl⟩ := t₀.full _ rel.1
  obtain ⟨q,y,t,d,e,o,le⟩ := locate σ₀ h₀ f ((t₀.compares _ _ l (permit σ₀ f)).mp rel.2.2) l j
  refine ⟨q,v,y,t,d,e,o,le,?_⟩
  intro X x dx r m n m₀
  obtain ⟨Z,hz,loc⟩ := w X x
  obtain ⟨_,tn⟩ := sheets V a R R
  obtain ⟨Y,_,big⟩ := tn X
  have ec := reflected σ₀.site h k ops hit st
    (fun _ j _ _ => functional σ₀ j) x s loc big W₀ (sheet_valid σ₀ h₀ W₀ t₀ big)
  obtain ⟨v',o',d'⟩ := fiber_below σ₀ t m n m₀
  have g := permit σ₀ o'
  have a₁ := all _ hz (sub_sheet σ₀.site h loc s) _ (sheet_dense σ₀ h₀ W₀ t₀ dx big) ec
  obtain ⟨_,hy,li⟩ := a₁ _ ⟨t₀.names _ g,rel.1,(t₀.compares _ _ g l).mpr d'⟩
  obtain ⟨x',u',b',⟨x₀,x₁,x₂,x₃,x₄⟩,g',rfl⟩ := (points σ₀.site h loc _).mp hy
  exact ⟨_,x₁,x₂,back σ₀ h₀ W₀ t₀ o' ⟨x₀,x₃,b',g',x₄⟩ li⟩

end IU13B2.Dyadic.InternalTree.Rise
