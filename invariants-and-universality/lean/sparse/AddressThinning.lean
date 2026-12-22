module

public import GraphAddressReadback
public import SmallCoverTailMinimum

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper

open IU.Root
variable {κ : Cardinal.{u}} {I V : Type u} {b : I → Cardinal.{u}}
variable (P : AddressPools b) (U : ∀ i, SimpleGraph (b i).ord.ToType)

abbrev NameMenu (κ : Cardinal.{u}) :=
  IndependentMenu (VertexName P κ) b

def selectedNames {κ : Cardinal.{u}} (A : NameMenu P κ) : Set (AddressSpace P κ) :=
  {x | x.2 ∈ (A x.1).val}

def selectedNameGraph {κ : Cardinal.{u}} (A : NameMenu P κ) :
    SimpleGraph (selectedNames P A) :=
  (nameGraph P U κ).induce (selectedNames P A)

theorem mk_selected_through_le {κ r : Cardinal.{u}} (A : NameMenu P κ)
    (hr : ℵ₀ ≤ r) (hI : Cardinal.mk I ≤ r) :
    Cardinal.mk {x : selectedNames P A | b x.val.1 ≤ r} ≤ r := by
  let E := {i : I // b i ≤ r}
  let f (x : {x : selectedNames P A | b x.val.1 ≤ r}) :
      Σ i : E, (A i.val).val :=
    ⟨⟨x.val.val.1,x.property⟩,⟨x.val.val.2,x.val.property⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : (Σ i : E, (A i.val).val) => (⟨z.1.val,z.2.val⟩ : AddressSpace P κ)) h
  apply (Cardinal.mk_le_of_injective hf).trans
  rw [Cardinal.mk_sigma]
  exact ((Cardinal.sum_le_mk_mul_iSup _).trans (mul_le_mul'
    ((Cardinal.mk_subtype_le _).trans hI)
    (ciSup_le' fun i : E => (A i.val).property.trans i.property))).trans_eq (Cardinal.mul_eq_self hr)

theorem mk_selectedNames_le {κ : Cardinal.{u}} (A : NameMenu P κ)
    (hκ : ℵ₀ ≤ κ) (hI : Cardinal.mk I ≤ κ) (hb : ∀ i, b i ≤ κ) :
    Cardinal.mk (selectedNames P A) ≤ κ := by
  let f (x : selectedNames P A) : {x : selectedNames P A | b x.val.1 ≤ κ} := ⟨x,hb x.val.1⟩
  exact (Cardinal.mk_le_of_injective (f := f) (fun _ _ h => congrArg Subtype.val h)).trans
    (mk_selected_through_le P A hκ hI)

namespace ReadbackInput

variable {P U} {G : SimpleGraph V} (F : ReadbackInput G κ b U)

noncomputable def namesAt (i : I) (x : {x : V // F.entry x = i}) : VertexName P κ i :=
  x.property ▸ (F.nameOf P x.val).2

/-- Each guest requests at most b names at entry b, by the proved size
of that very filtration level, not by the cardinal of the name bank. -/
noncomputable def requiredNames : NameMenu P κ := fun i =>
  ⟨Set.range (F.namesAt (P := P) i), by
    let f (x : {x : V // F.entry x = i}) : F.layer i :=
      ⟨x.val,F.layer_mono ((congrArg b x.property).le) (F.entry_mem x.val)⟩
    exact Cardinal.mk_range_le.trans ((Cardinal.mk_le_of_injective (f := f)
      (fun _ _ h => Subtype.ext (congrArg (fun z : F.layer i => z.val) h))).trans (F.layer_size i))⟩

theorem nameOf_mem_required (x : V) :
    (F.nameOf P x).2 ∈ (F.requiredNames (P := P) (F.entry x)).val :=
  ⟨⟨x,rfl⟩,rfl⟩

/-- Restrict the induced embedding to any simultaneous menu containing
every guest request. In particular the graph of names may be thinned
without deleting a true edge or adding an edge inside the image. -/
noncomputable def embedInSelected (hb : Function.Injective b) (A : NameMenu P κ)
    (hA : ∀ i, (F.requiredNames i).val ⊆ (A i).val) : G ↪g selectedNameGraph P U A where
  toFun x := ⟨F.nameOf P x,hA _ (F.nameOf_mem_required x)⟩
  inj' := fun _ _ h => F.nameOf_injective P (congrArg Subtype.val h)
  map_rel_iff' := F.nameOf_adj_iff P hb _ _

@[simp] theorem embedInSelected_label (hb : Function.Injective b) (A : NameMenu P κ)
    (hA : ∀ i, (F.requiredNames i).val ⊆ (A i).val) (x : V) :
    (F.embedInSelected hb A hA x).val.2.label.value = valency G x :=
  F.nameOf_label P x

end ReadbackInput

/-- One family of selected name graphs works simultaneously for all guests
with the fixed ordinary coordinates. The cardinal cutoff holds through
every entry size r. Degree labels are exact, but ambient valencies have
not yet been capped. -/
theorem address_bank_first_thinning (κ q : Cardinal.{u})
    (hb : Function.Injective b)
    (hBank : IndependentMenuCover (VertexName P κ) b q) :
    ∃ T : Set (NameMenu P κ), Cardinal.mk T ≤ q ∧
      ∀ (W : Type u) (G : SimpleGraph W) (_F : ReadbackInput G κ b U),
        ∃ A ∈ T, ∃ e : G ↪g selectedNameGraph P U A,
          ∀ x, (e x).val.2.label.value = valency G x := by
  obtain ⟨T,hT,hCov⟩ := hBank
  refine ⟨T,hT,fun W G F => ?_⟩
  obtain ⟨A,hA,h⟩ := hCov (F.requiredNames (P := P))
  exact ⟨A,hA,F.embedInSelected hb A h, F.embedInSelected_label hb A h⟩

#print axioms mk_selected_through_le
#print axioms address_bank_first_thinning

end IU.ValencyUpper

