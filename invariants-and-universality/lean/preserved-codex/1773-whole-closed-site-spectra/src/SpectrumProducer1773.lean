import SpectrumProduct1773
import IU1772WitnessedProduct

/-! Extract the products once. Every assertion about an extension, including the fresh subsets, is made on that very product. No second choice of a family of products occurs. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace ClosedSites.Model.Preparation
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Shared
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open scoped Classical
variable {M N D L V T E J X Y I A R H U K a b c i p r S : ZFSet.{u}} {δ : Ordinal.{u}}
variable {Q : InternalForcing M} {G : Set Q.Conditions}
variable {P : Input M D → InternalForcing M}

open Fusion.Collect Fusion.Indices

def OnProduct (Z : GroundZF M) (h : Hyp M D L) (d : Data M D L V T E J X Y)
    (s : Input M D) (Q : InternalForcing M) :=
  let j := selected D L T s.val
  let args := triple (Code.old Z Q h.index) (Code.old Z Q d.values)
    (Code.old Z Q (Shared.ground_table d s).selected.1)
  let φ := displayCode (ground_space Q Z)
  (Countable ↥M → ¬ Forbidden Z Q Set.univ ∧
    (∀ p, ∃ q, Q.le q p ∧ Force Q q args φ) ∧
    (∀ p : Q.Conditions, ∃ G, Generic Q G ∧ p ∈ G)) ∧
  ∀ G : Set Q.Conditions, Generic Q G →
    let N := extension Q G
    ¬ Forbidden Z Q G ∧ Display N D V j ∧ (∃ p ∈ G, Force Q p args φ) ∧
    M ⊆ N ∧ (∃ x ∈ N, x ∉ M) ∧
    (∀ i ∈ D, ∀ n t e, Labels L V T E i n t e → ∃ x ∈ N, Relative.Sub x n ∧ x ∉ M) ∧
    Space N ∧ GroundBase N ∧ Indexing N ∧ CollectionZF N ∧
    (∀ x, OrdinalSet x → (x ∈ N ↔ x ∈ M)) ∧
    Preserves M N ∧ Singular N L ∧ Cof N L D ∧ Scale N D L V ∧ Table N D L V s.val T E j ∧
    (∀ r ∈ N, Infinite N r → InfinitePart N D V j r {∅}) ∧
    (∀ r ∈ N, Singular N r → SingularPart N j r {∅})

/-- A theorem obtained from the verified prescribed product, including its exact
selection table, truth of Display, avoidance of Forbidden, and generic existence
through every condition for countable grounds. -/
theorem Producer1772 (Z : GroundZF M)
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M)
    (h : Hyp M D L) (z : CollectionZF M) (ac : Indexing M) (hv : V ∈ M)
    (scale : Scale M D L V) :
    ∃ T E J X Y, ∃ d : Data M D L V T E J X Y, ∃ P : Input M D → InternalForcing M,
      SameProducts d P ∧ ∀ s, OnProduct Z h d s (P s) := by
  obtain ⟨T,E,J,X,Y,d,O,om,o,l,B,bm,lang,Ξ,sr,ix,u⟩ :=
    Prescribed.uni_val_mixed Z down h z ac hv scale
  have per (s : Input M D) : ∃ Q : InternalForcing M,
      ProductAt d O B Ξ om o s Q ∧ OnProduct Z h d s Q := by
    obtain ⟨J',j,F,fm,f,b,top,carrier,order,q,v⟩ := u s.val s.property.1 s.property.2
    have eq := (tables_equal scale j (Shared.ground_table d s)).2.2
    subst J'
    refine ⟨b.forcing,⟨F,fm,f,b,rfl,top,carrier,order⟩,q,?_⟩
    intro G g
    obtain ⟨pr,bad,a,t,cf,_,_,ia,co,inc,W,base,_,ord,sg,ds,p,si,inf,sites,_⟩ := v G g
    have fresh (i) (hi : i ∈ D) (n t e) (lab : Labels L V T E i n t e) :=
      Witnessed.new_subset d h inc W hi lab (sites _ hi _ _ _ lab).2.1
        (sites _ hi _ _ _ lab).2.2.1
    obtain ⟨i,hi⟩ := index_nonempty h scale
    obtain ⟨n,t₀,e,lab⟩ := d.labels hi
    obtain ⟨x,xm,_,out⟩ := fresh i hi n t₀ e lab
    exact ⟨bad,ds,p,inc,⟨x,xm,out⟩,fresh,W,base,ia,co,ord,pr,sg,cf,a,t,
      fun _ m k => (inf _ m k).1,si⟩
  choose P cert using per
  exact ⟨T,E,J,X,Y,d,P,⟨O,om,o,l,B,bm,lang,Ξ,sr,ix,fun s => (cert s).1⟩,fun s => (cert s).2⟩

end ClosedSites.Model.Preparation
end
