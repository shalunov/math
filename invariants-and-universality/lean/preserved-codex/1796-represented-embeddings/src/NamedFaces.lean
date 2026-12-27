import ApplyOmission
import Specialization
import FaceApplications1794
import FaceDecoders1794

/-!
# The fixed-cardinal forcing inputs at the original §17.9.4 interface

The calculation in the regular-open algebra of the cube feeds the public
§16.3.1 index and the actual §17.9.4 transfer theorem. We also apply the
finite partial function presentation from §17.9.4 itself. The conclusions
about named decoders quantify over arbitrary well-founded names, including
label families on every Boolean piece.
-/

namespace FixedCardinal
open Cardinal EastonBV EastonBV.Name IU1794 IU1631
universe u

variable {κ θ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]

theorem index_card (κ : Cardinal.{u}) :
    #(IU1632.Index (Cohen.Algebra κ) (Color κ)) =
    #(Cohen.Partition κ κ.ord.ToType) := by
  apply Cardinal.eq.mpr
  exact ⟨⟨fun i => ⟨i.piece,i.apart,i.total⟩, fun p => ⟨p.val,p.property.2,p.property.1⟩,
    fun _ => rfl, fun _ => rfl⟩⟩

/-- Instantiates the nominal §16.3.1 transfer and §17.9.4 theorems with
the partition count and real enumeration proved in this development. -/
theorem cube_faces (h : GCH.{u}) :
    IU1631.Result (Cohen.Algebra fixedK.{u}) fixedK ∧
    Power.Exact (Cohen.Algebra fixedK.{u}) ℵ₀ fixedK ∧
    AllFaces (Cohen.Algebra fixedK.{u}) fixedK fixedTheta := by
  have H := fixed_cohen h
  have hk := fixedK_uncountable.{u}.le
  have hi := (index_card _).trans H.partitions
  have tr := ((IU1631.exactTransfer _ hk).1 _).2.1 hi
  obtain ⟨f,hf,hd,_⟩ := cohen_reals hk H.omega_power
  have hr := count_reals hk H.omega_power tr f (by rwa [ord_aleph0]) hd
  have hc : ℵ₀ < fixedK.{u}.ord.cof := by rw [H.cofinality]; exact aleph0_lt_aleph_one
  refine ⟨tr,hr,?_⟩
  rw [show fixedTheta.{u} = IU1794.theta fixedK.{u}.ord.cof from H.theta]
  exact from_transfer H.singular H.limit hc tr hr

/-- The ground exact number at the original nominal type. This
statement makes no assertion that the ground continuum equals κ. -/
theorem ground_number (h : AllFaces B κ θ) : IU179.FaceNumbers κ θ := by
  intro n hn
  obtain ⟨I,fi,nt,X,he,hX⟩ := h.2 n hn
  exact ⟨I,X,by rw [mk_fintype,he],fun i => (hX.ground.axes i).le,hX.ground.exactNumber⟩

/-- The named counterpart of IU179.TaggedOmission. Each label and output,
and each decoder graph, is allowed to be a new name. -/
def WTaggedOmission (B : Type u) [CompleteBooleanAlgebra B] (κ θ : Cardinal.{u}) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ (I : Type u) (X : I → Type u),
    #I = n ∧ (∀ i, checkedBound B θ (X i)) ∧
    ∀ (p : B) (J : Type u), #J < 2 ^ κ → ∀ D : J → Name B,
      (∀ j, p ≤ outputDecoder I κ (Cantor B) (D j)) →
      ∃ A : Tuple X → Name B,
        (∀ x, p ≤ sub (A x) (check (ordPreset (ℵ₀ : Cardinal.{u}).ord))) ∧
        ∀ (j : J) (f : TaggedFace X → Name B),
          p ⊓ ((⨅ a, mem (f a) (check (ordPreset κ.ord))) ⊓
            ⨅ x : Tuple X, atTuple (D j) (fun i => f (tag X x i)) (A x)) = ⊥

theorem named_omission (h : AllFaces B κ θ) : WTaggedOmission B κ θ := by
  intro n hn
  obtain ⟨I,fi,nt,X,he,hX⟩ := h.2 n hn
  refine ⟨I,X,by rw [mk_fintype,he],hX.sizes.axes,?_⟩
  intro p J hj D hd
  exact hX.omitDecoders hj D hd

/-- Both powerset calculations and the obstruction, for the actual
Cohen finite-condition forcing of the nominal §17.9.4 application. -/
theorem finite_condition_faces (h : GCH.{u}) :
    Power.Exact (CohenAlgebra fixedK.{u}) ℵ₀ fixedK ∧
    Power.Exact (CohenAlgebra fixedK.{u}) fixedK (2 ^ fixedK) ∧
    AllFaces (CohenAlgebra fixedK.{u}) fixedK fixedTheta ∧
    WTaggedOmission (CohenAlgebra fixedK.{u}) fixedK fixedTheta := by
  obtain ⟨hc,_,ha⟩ := IU1794.gch_extension h
  obtain ⟨I,fi,nt,X,_,hX⟩ := ha.2 2 le_rfl
  exact ⟨hc,hX.power,ha,named_omission ha⟩

end FixedCardinal
