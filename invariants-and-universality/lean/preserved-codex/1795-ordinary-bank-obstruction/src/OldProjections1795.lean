import GroundSlots1795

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

variable {D E P : Type u} [Preorder P] {e : Presentation P B} {F : FilterOn M P}

def Labels (M : Hull.{u}) (D : Type u) :=
  ∀ i j : D, Has M i → Has M j → (key M i).Equiv (key M j) → i = j

theorem oldLabels (l : Link e F m) (hd : Own M (carrierCode D)) : Labels M D := by
  intro i j hi hj h
  have a : Own M (IU1632.Raw.label i) := l.cl.child _ hd i hi
  have b : Own M (IU1632.Raw.label j) := l.cl.child _ hd j hj
  exact IU1632.Raw.label_inj i j ((l.toChart.oldEq a b).mp h)

def ProjectsTo (V : S.{u}) (M : Hull.{u}) (f : D → E) :=
  ∃ r ∈ V, SetFunction (axisSet M D) (axisSet M E) r ∧
    ∀ s : D, Has M s → pairSet (key M s) (key M (f s)) ∈ r

theorem oldGraph (l : Link e F m) (same : V.Equiv (extension F)) (f : D → E)
    (hd : Own M (carrierCode D)) (he : Own M (carrierCode E)) (hg : Own M (linkCode f))
    (hf : ∀ s, Has M s → Has M (f s)) : ProjectsTo V M f := by
  let r := old M (linkCode f)
  have inner : r ∈ V := (PSet.Mem.congr_right same).mpr (PSet.subset_iff.mp
    (l.toChart.base_in l.code) ((base_mem _).mpr ⟨_,hg,.refl _⟩))
  have mem (z) : z ∈ r ↔ ∃ s : D, Has M s ∧
      z.Equiv (pairSet (key M s) (key M (f s))) := by
    rw [show r = old M (linkCode f) from rfl,old_mem]
    apply exists_congr
    intro s
    apply and_congr_right
    intro hs
    have a : Own M (IU1632.Raw.label s) := l.cl.child _ hd s hs
    have b : Own M (IU1632.Raw.label (f s)) := l.cl.child _ he _ (hf _ hs)
    have p := l.toChart.oldPair a b
    exact ⟨fun h => h.trans p,fun h => h.trans p.symm⟩
  refine ⟨r,inner,⟨?_,?_⟩,fun s hs => (mem _).mpr ⟨s,hs,.refl _⟩⟩
  · intro z hz
    obtain ⟨s,hs,h⟩ := (mem z).mp hz
    exact ⟨_,(axis_mem D _).mpr ⟨_,hs,.refl _⟩,_,(axis_mem E _).mpr
      ⟨_,hf _ hs,.refl _⟩,h⟩
  intro z hz
  obtain ⟨s,hs,eq⟩ := (axis_mem D _).mp hz
  have read (y) (h : pairSet z y ∈ r) : y.Equiv (key M (f s)) := by
    obtain ⟨t,ht,q⟩ := (mem _).mp h
    obtain ⟨u,v⟩ := groundPair_inj q
    have w := oldLabels l hd t s ht hs (u.symm.trans eq)
    subst t
    exact v
  exact ⟨⟨_,(axis_mem E _).mpr ⟨_,hf _ hs,.refl _⟩,
    (mem _).mpr ⟨_,hs,pairSet_congr eq (.refl _)⟩⟩,fun _ _ _ _ a b =>
      (read _ a).trans (read _ b).symm⟩

variable {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}

structure Slots (V : S.{u}) (M : Hull.{u}) (X : I → Type u) : Prop where
  seed : Nonempty (Tuple (Axes X M))
  axis : ∀ i, axisSet M (X i) ∈ V
  labels : ∀ i, Labels M (X i)
  faces : Labels M (TaggedFace X)
  point : ∀ x : Tuple (Axes X M), Has M (coord X (forget X x))
  face : ∀ a : TaggedFace (Axes X M), Has M (forgetFace X a)
  components : FaceClosed M X
  project : ∀ i, ProjectsTo V M (axisOf X i)
  erase : ∀ i, ProjectsTo V M (faceOf X i)

theorem slots (l : Link e F m) (same : V.Equiv (extension F))
    {G' : Generic M B} (d : Domains G' κ X) (s : SlotNames M X)
    (t : FaceClosed M X) : Slots V M X := by
  obtain ⟨x,hx⟩ := s.seed
  exact ⟨⟨fun i => ⟨x i,(d.closed.tuple x).mp hx i⟩⟩,fun i =>
    (PSet.Mem.congr_right same).mpr (PSet.subset_iff.mp (l.toChart.base_in l.code)
      ((base_mem _).mpr ⟨_,s.axis i,.refl _⟩)),fun i => oldLabels l (s.axis i),
    oldLabels l s.face,fun y => d.point _ ((d.closed.tuple _).mpr fun i => (y i).property),
    d.closed.face,t,fun i => oldGraph l same _ s.site (s.axis i) (s.proj i)
      (fun z hz => (d.closed.tuple _).mp (d.fromPoint z hz) i),
    fun i => oldGraph l same _ s.site s.face (s.drop i)
      (fun z hz => d.tagKey _ (d.fromPoint z hz) i)⟩

end IU1795.Ordinary.Transport
end
