import IU1772AnchorNames
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Anchor
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem chain_table (B : GroundZF M) (h : Hyp M D L) (ip : Indexed M P.carrier)
    (om : O ∈ M) (o : Digits O) (cm : C ∈ M) (hn : n ∈ M) (ht : t ∈ M)
    (em : e ∈ M) (am : A ∈ M) (ic : Indexed M χ) (oc : OrdinalSet χ) (U T : Code P)
    (name : ∀ G : Set P.Conditions, Generic P G → U.get G = sectionH (extension P G) χ) :
    ∃ R ∈ M, ∃ Y ∈ M, ∀ j ∈ e, ∀ X ∈ A, ∃ N : Code P,
      N.raw = fiber R Y (pair j X) ∧ N.raw ⊆ R ∧
      ∀ G : Set P.Conditions, Generic P G →
        (∃ F ∈ U.get G, Quality (extension P G) O C n t (U.get G) X (T.get G) j F) →
          N.get G ∈ U.get G ∧ Quality (extension P G) O C n t (U.get G) X (T.get G) j (N.get G) := by
  have W := ground_space P B
  have iv := Indexed.product W h ic ic
  have ib := Indexed.product W h iv ip
  obtain ⟨Z,p⟩ := W.power ib.1
  obtain ⟨_,s,sm,si,J,jm,idx⟩ := Indexed.product W h ic (Indexed.power W h ib p)
  obtain ⟨D,f⟩ := filter_name B P
  obtain ⟨R,rm,Y,ym,d⟩ := selection_table B om o cm hn ht ic.1 iv.1 jm sm em am U T D
  refine ⟨_,rm,_,ym,?_⟩
  intro j je X k
  obtain ⟨N,m,b,r⟩ := d _ je _ k
  refine ⟨_,m,b,?_⟩
  rintro G g ⟨F,fu,w⟩
  have eq := name G g
  obtain ⟨a,ks,u⟩ := labelled B g ic.1 oc p idx (f G g) (eq ▸ fu)
  obtain ⟨H,hu,q,l⟩ := minimum oc si.1.1 idx ⟨a,ks,F,fu,u,w⟩
  have tr : Transitive (U.get G) := by rw [eq]; exact section_transitive (generic_space B g)
  have y : N.get G = H := ZFSet.ext fun x => (r _ g x).trans
    ⟨fun b => (l x).mp b.2,fun b => ⟨tr _ hu b,(l x).mpr b⟩⟩
  rw [y]
  exact ⟨hu,q⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Anchor
end
