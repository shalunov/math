module

public import RootTwoNumber

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root

/-- The exact printed cofinal set can be represented in the carrier universe,
with no cardinal arithmetic assumptions beyond the book's hypotheses. -/
theorem singularScales (κ : Cardinal.{u}) (hSing : κ.IsSingular) (S : Set Cardinal.{u})
    (hInf : ∀ i ∈ S, ℵ₀ ≤ i) (hBelow : ∀ i ∈ S, i < κ)
    (hIndex : ∀ i ∈ S, Cardinal.mk S ≤ Cardinal.lift.{u+1} i)
    (hCof : ∀ d < κ, ∃ i ∈ S, d ≤ i) :
    ∃ (J : Type u) (e : J ≃ S), Nonempty J ∧ Scales J κ (fun i : J => (e i).1) := by
  classical
  obtain ⟨i₀, hi₀, _⟩ := hCof 0 hSing.pos
  have liftId (a : Cardinal.{u+1}) : Cardinal.lift.{u} a = a :=
    Cardinal.lift_id'.{u,u+1} a
  have hEmbed : Cardinal.lift.{u} (Cardinal.mk S) ≤
      Cardinal.lift.{u+1} (Cardinal.mk i₀.out) := by
    simpa only [liftId, Cardinal.mk_out] using hIndex i₀ hi₀
  obtain ⟨inj⟩ := Cardinal.lift_mk_le'.mp hEmbed
  let : Small.{u} S := small_of_injective inj.injective
  let J : Type u := Shrink S
  let e : J ≃ S := (equivShrink S).symm
  let _ : Nonempty J := ⟨e.symm ⟨i₀,hi₀⟩⟩
  let b : J → Cardinal.{u} := fun i => (e i).1
  have hIndex' (j : J) : Cardinal.mk J ≤ b j := by
    apply Cardinal.lift_le.mp
    have he : Cardinal.lift.{u+1} (Cardinal.mk J) = Cardinal.mk S := by
      simpa only [liftId] using Cardinal.mk_congr_lift e
    exact he.trans_le (hIndex (e j).1 (e j).2)
  have hBdd : BddAbove (Set.range b) :=
    ⟨κ, by rintro _ ⟨i,rfl⟩; exact (hBelow (e i).1 (e i).2).le⟩
  have hSup : (⨆ i : J, b i) = κ := by
    refine le_antisymm (ciSup_le fun i => (hBelow (e i).1 (e i).2).le) ?_
    by_contra! hh
    obtain ⟨i,hi,hhle⟩ := hCof (Order.succ (⨆ i : J, b i))
      (hSing.isSuccLimit.succ_lt hh)
    have hreach : b (e.symm ⟨i,hi⟩) ≤ ⨆ j : J, b j := le_ciSup hBdd (e.symm ⟨i,hi⟩)
    have hreach' : i ≤ ⨆ j : J, b j := by simpa [b] using hreach
    exact (not_le_of_gt (Order.lt_succ _)) (hhle.trans hreach')
  exact ⟨J,e,⟨e.symm ⟨i₀,hi₀⟩⟩,
    ⟨hSing.aleph0_le, fun i => hInf (e i).1 (e i).2,
      fun i => hBelow (e i).1 (e i).2, hIndex', hSup⟩⟩

/-- Shared graph geometry and exact all-budgets rooted host spectrum. -/
def RootedIsoCount {I : Type u} {κ : Cardinal.{u}} {b : I → Cardinal.{u}}
    (packing : Tuple b → PointedCode κ) : Prop :=
    (∀ X : Tuple b, Cardinal.mk (packing X).base.verts = κ ∧
      (packing X).base.graph.Connected ∧ ∀ x, valency (packing X).base.graph x < κ) ∧
    (∀ c : Cardinal.{u}, Order.cof (Tuple b) ≤ c ↔
      CofinalAt (fun (X : Tuple b) (Y : CappedPointed κ) => RootedIsoValEmb (packing X) Y.1) c) ∧
    (∀ c : Cardinal.{u}, Order.cof (Tuple b) ≤ c ↔
      CofinalAt (fun (X : Tuple b) (Y : PointedCode κ) => RootedIsoValEmb (packing X) Y) c)

/-- Edition VII uni:val:root, rooted isometric, precisely L=1 and L=2, with
actual singular κ and a cofinal cardinal set below κ. The first family has
radius two; the second is its once-subdivided family before normalization. -/
theorem uni_val_root_singular_one_two (κ : Cardinal.{u}) (hSing : κ.IsSingular)
    (S : Set Cardinal.{u}) (hInf : ∀ i ∈ S, ℵ₀ ≤ i) (hBelow : ∀ i ∈ S, i < κ)
    (hIndex : ∀ i ∈ S, Cardinal.mk S ≤ Cardinal.lift.{u+1} i)
    (hCof : ∀ d < κ, ∃ i ∈ S, d ≤ i) :
    ∃ (J : Type u) (e : J ≃ S) (hJ : Nonempty J),
      letI := hJ
      ∃ s : Scales J κ (fun i : J => (e i).1),
        RootedIsoCount (pack s) ∧ (∀ X, (pack s X).base.graph.radius = 2) ∧
        RootedIsoCount (packTwo s) := by
  obtain ⟨J,e,hJ,s⟩ := singularScales κ hSing S hInf hBelow hIndex hCof
  let _ : Nonempty J := hJ
  obtain ⟨hgeo,hi,ha⟩ := uni_val_root_one_isometric s
  have h₁ : RootedIsoCount (pack s) :=
    ⟨fun X => ⟨(hgeo X).1,(hgeo X).2.1,(hgeo X).2.2.2⟩,hi,ha⟩
  exact ⟨J,e,hJ,s,h₁,fun X => (hgeo X).2.2.1,uni_val_root_two_isometric s⟩

#print axioms uni_val_root_singular_one_two

end IU.Root
