import GroupIdentities1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

open IU1796.WordHost
variable {τ : Ordinal.{u}} {L : W.{u}}

abbrev dom (M : Hull.{u}) (τ : Ordinal.{u}) := old M (ordPreset τ)
abbrev idx (M : Hull.{u}) {τ : Ordinal.{u}} (i : τ.ToType) := old M (ordLabel τ i)
abbrev ordinalKey (M : Hull.{u}) (τ : Ordinal.{u}) (i : Trace M τ.ToType) := idx M i.val

def Axis (M : Hull.{u}) (τ : Ordinal.{u}) :=
  Own M (ordPreset τ) ∧ ∀ i : τ.ToType, Has M i → Own M (check (ordLabel τ i) : W.{u})

theorem axis (τ : Ordinal.{u}) : ∀ᶠ M in club, Axis M τ := by
  exact (own (ordPreset τ)).and (diagonalS fun i => own (check (ordLabel τ i) : W.{u}))

theorem dom_spans (M : Hull.{u}) (τ : Ordinal.{u}) : Spans (dom M τ) (ordinalKey M τ) := by
  intro z
  rw [dom,old_mem,ordPreset]
  exact ⟨fun ⟨i,hi,e⟩ => ⟨⟨i,hi⟩,e⟩,fun ⟨i,e⟩ => ⟨i.val,i.property,e⟩⟩

variable (l : Linked H m)
include l

theorem dom_mem (u : Axis M τ) : dom M τ ∈ extension H :=
  PSet.subset_iff.mp (l.toChart.base_in l.code) ((base_mem _).mpr ⟨_,u.1,.refl _⟩)

theorem key_distinct (u : Axis M τ) : Distinct (ordinalKey M τ) := by
  intro i j e
  apply Subtype.ext
  apply ordLabel_inj
  apply check_inj (G := G)
  apply (equal l (u.2 _ i.property) (u.2 _ j.property)).mp
  simpa only [read,eval_check] using e

theorem ordinal_at (u : Axis M τ) {i : τ.ToType} (hi : Has M i) (o : Own M L)
    {x : W.{u}} (hx : Own M x) :
    pairSet (idx M i) (read H x) ∈ read H L ↔ G.holds (itemAt L i x) := by
  have h := u.2 i hi
  have e := l.toChart.pair h hx
  rw [eval_check] at e
  exact (PSet.Mem.congr_left e).symm.trans (member l (m.laws.pairs _ h _ hx) o)

theorem entry_iff (u : Axis M τ) {i : τ.ToType} (hi : Has M i) (o : Own M L)
    (n : Names M D) :
    GroupEntry G L i D ↔ pairSet (idx M i) (read H (pack D)) ∈ read H L := by
  constructor
  · rintro ⟨x,hx,v,e⟩
    exact (PSet.Mem.congr_left (pairSet_congr (.refl _) ((equal l hx n.packaged).mpr e))).mp
      ((ordinal_at l u hi o hx).mpr v)
  · intro v
    exact ⟨_,n.packaged,(ordinal_at l u hi o n.packaged).mp v,reflexive _ _⟩

theorem ordinal_edges (u : Axis M τ) (f : τ.ToType → W.{u})
    (k : ∀ i, Has M i → Own M (f i)) :
    Edges (read H (namedFamilyGraph (ordLabel τ) f)) (ordinalKey M τ)
      (fun i => read H (f i.val)) := by
  have eq (i : τ.ToType) (hi : Has M i) := l.toChart.pair (u.2 _ hi) (k _ hi)
  simp only [eval_check] at eq
  intro z
  rw [read,eval_mem]
  obtain ⟨p,hp⟩ := H.nonempty
  exact ⟨fun ⟨i,hi,_,e⟩ => ⟨⟨i,hi⟩,e.trans (eq _ hi)⟩,
    fun ⟨i,e⟩ => ⟨i.val,i.property,⟨p,hp,le_top⟩,e.trans (eq i.val i.property).symm⟩⟩

end IU1796.OrdinaryGroups
