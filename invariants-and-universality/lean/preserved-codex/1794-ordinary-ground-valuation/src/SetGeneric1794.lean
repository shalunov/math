import SetValuation1794

/-! Start with an ordinary set filter, before any quotient construction.
Read every ground dense set in the order of the original conditions. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I P : Type u} [CompleteBooleanAlgebra B] [Preorder P] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}


def SetGeneric (V C R g : SetObj.{u}) : Prop :=
  g ⊆ C ∧ (∃ x, x ∈ g) ∧
  (∀ x ∈ g, ∀ y ∈ C, pairSet x y ∈ R → y ∈ g) ∧
  (∀ x ∈ g, ∀ y ∈ g, ∃ z ∈ g, pairSet z x ∈ R ∧ pairSet z y ∈ R) ∧
  (∀ D ∈ V, D ⊆ C → (∀ x ∈ C, ∃ y ∈ C, y ∈ D ∧ pairSet y x ∈ R) → ∃ z ∈ g, z ∈ D)

def orderSet (M : Hull.{u}) (P : Type u) [Preorder P] : SetObj.{u} :=
  .mk (ULift.{u+1} {s : Trace M P × Trace M P // s.1.val ≤ s.2.val}) fun s =>
    pairSet (key M s.down.val.1.val) (key M s.down.val.2.val)

omit [Preorder P] in
theorem ordinalLabel (p : P) : ∃ a : Ordinal.{u}, Raw.label p = ordPreset a := by
  unfold Raw.label ordLabel
  exact ⟨_,rfl⟩

theorem old_lt {a b : Ordinal.{u}} (h : a < b) :
    ∀ᶠ M in club, old M (ordPreset a) ∈ old M (ordPreset b) := by
  let i : b.ToType := Ordinal.ToType.mk ⟨a,h⟩
  have hb : ordPreset b = .mk b.ToType (fun i => ordPreset i.toOrd.val) := by rw [ordPreset]
  filter_upwards [has i] with M hi
  rw [hb,old_mem]
  refine ⟨i,hi,?_⟩
  change (old M (ordPreset a)).Equiv (old M
    (ordPreset (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨a,h⟩)).val))
  rw [OrderIso.symm_apply_apply]

omit [Preorder P] in
theorem separates : ∀ᶠ M in club, ∀ p : P, Has M p → ∀ q : P, Has M q →
    (key M p).Equiv (key M q) → p = q := by
  apply diagonalS
  intro p
  apply diagonalS
  intro q
  obtain ⟨a,ha⟩ := ordinalLabel p
  obtain ⟨b,hb⟩ := ordinalLabel q
  unfold key
  rw [ha,hb]
  rcases lt_trichotomy a b with h | h | h
  · exact (old_lt h).mono fun _ hm e => (PSet.mem_irrefl _
      ((PSet.Mem.congr_right e).mpr hm)).elim
  · exact Eventually.of_forall fun _ _ => Raw.label_inj _ _
      (ofLabel ha hb h)
  · exact (old_lt h).mono fun _ hm e => (PSet.mem_irrefl _
      ((PSet.Mem.congr_right e).mp hm)).elim
where
  ofLabel {p q : P} {a b : Ordinal.{u}} (h : Raw.label p = ordPreset a)
      (k : Raw.label q = ordPreset b) (l : a = b) : (Raw.label p).Equiv (Raw.label q) := by
    rw [h,k,l]

theorem order_trace :
    ∀ᶠ M in club, ∀ p : P, Has M p → ∀ q : P, Has M q →
      (pairSet (key M p) (key M q) ∈ orderSet M P ↔ p ≤ q) := by
  filter_upwards [separates (P := P)] with M h p hp q hq
  rw [orderSet,PSet.mem_def]
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨e,f⟩ := groundPair_inj hs
    rw [h _ hp _ s.down.val.1.property e,h _ hq _ s.down.val.2.property f]
    exact s.down.property
  · intro h'
    exact ⟨⟨⟨(⟨p,hp⟩,⟨q,hq⟩),h'⟩⟩,.refl _⟩

def denseCode {P : Type u} (s : Set P) : PSet.{u} :=
  .mk s fun t => Raw.label t.val

theorem meets_trace : ∀ᶠ M in club, ∀ s : Set P, Has M s → Dense s →
    old M (denseCode s) ∈ base M ∧
    (∀ z ∈ old M (denseCode s), ∃ q ∈ s, Has M q ∧ z.Equiv (key M q)) ∧
    (∀ p : P, Has M p → ∃ q : P, Has M q ∧ q ≤ p ∧ key M q ∈ old M (denseCode s)) := by
  have step : ∀ᶠ M in club, ∀ s : Set P, Has M s → ∀ p : P, Has M p → Dense s →
      ∃ q : s, Has M q ∧ q.val ≤ p := by
    apply diagonalS
    intro s
    apply diagonalS
    intro p
    by_cases h : Dense s
    · obtain ⟨q,hq,hp⟩ := h p
      exact (has (⟨q,hq⟩ : s)).mono fun _ hm _ => ⟨_,hm,hp⟩
    · exact Eventually.of_forall fun _ hd => (h hd).elim
  filter_upwards [diagonalS fun s : Set P => own (denseCode s),
    diagonalS fun s : Set P => diagonalS fun p : s => has p.val,step] with M o h d s hs hd
  refine ⟨(base_mem _).mpr ⟨_,o _ hs,.refl _⟩,?_,?_⟩
  · intro z hz
    obtain ⟨p,hp,ep⟩ := (old_mem _ _).mp hz
    exact ⟨_,p.property,h _ hs _ hp,ep⟩
  · intro p hp
    obtain ⟨q,hq,he⟩ := d _ hs _ hp hd
    exact ⟨_,h _ hs _ hq,he,(old_mem _ _).mpr ⟨q,hq,.refl _⟩⟩

theorem recover :
    ∀ᶠ M in club, ∀ g, SetGeneric (base M) (axisSet M P) (orderSet M P) g →
      ∃ H : FilterOn M P, Tracks H g := by
  filter_upwards [order_trace (P := P),meets_trace (P := P)] with M o d g h
  obtain ⟨sub,⟨x,hx⟩,up,dir,meet⟩ := h
  have rep (y) (hy : y ∈ g) := (axis_mem P _).mp ((PSet.subset_iff.mp sub) hy)
  obtain ⟨p,hp,ep⟩ := rep x hx
  let F := {q : P | Has M q ∧ key M q ∈ g}
  refine ⟨⟨F,fun _ h => h.1,⟨p,hp,(PSet.Mem.congr_left ep).mp hx⟩,?_,?_,?_⟩,
    fun _ h => ⟨fun k => ⟨h,k⟩,fun k => k.2⟩⟩
  · intro a ha b hb hab
    exact ⟨hb,up _ ha.2 _ ((axis_mem P _).mpr ⟨_,hb,.refl _⟩) ((o _ ha.1 _ hb).mpr hab)⟩
  · intro a ha b hb
    obtain ⟨z,hz,hza,hzb⟩ := dir _ ha.2 _ hb.2
    obtain ⟨r,hr,er⟩ := rep z hz
    exact ⟨r,⟨hr,(PSet.Mem.congr_left er).mp hz⟩,
      (o _ hr _ ha.1).mp ((PSet.Mem.congr_left (pairSet_congr er (.refl _))).mp hza),
      (o _ hr _ hb.1).mp ((PSet.Mem.congr_left (pairSet_congr er (.refl _))).mp hzb)⟩
  · intro s hs hd
    obtain ⟨hc,he,hf⟩ := d s hs hd
    have dense : ∀ y ∈ axisSet M P, ∃ z ∈ axisSet M P,
        z ∈ old M (denseCode s) ∧ pairSet z y ∈ orderSet M P := by
      intro y hy
      obtain ⟨a,ha,ea⟩ := (axis_mem P _).mp hy
      obtain ⟨b,hb,le,hb'⟩ := hf _ ha
      exact ⟨_,(axis_mem P _).mpr ⟨_,hb,.refl _⟩,hb',
        (PSet.Mem.congr_left (pairSet_congr (.refl _) ea)).mpr ((o _ hb _ ha).mpr le)⟩
    have subC : old M (denseCode s) ⊆ axisSet M P := by
      apply PSet.subset_iff.mpr
      intro y hy
      obtain ⟨_,_,ht,ey⟩ := he y hy
      exact (axis_mem P _).mpr ⟨_,ht,ey⟩
    obtain ⟨z,hz,hz'⟩ := meet _ hc subC dense
    obtain ⟨r,hr,hr',er⟩ := he _ hz'
    exact ⟨r,⟨hr',(PSet.Mem.congr_left er).mp hz⟩,hr⟩

end IU1794.Extension.Internal.Ordinary
end
