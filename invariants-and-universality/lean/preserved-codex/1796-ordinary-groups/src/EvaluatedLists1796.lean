import SetRealization1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

open IU1796.WordHost
variable {τ : Ordinal.{u}} {L : W.{u}} {F : SetObj.{u}}

/-- A whole ordinary function with exactly this domain and values in the extension.
No representation requirement on its entries. -/
def ListIn (H : FilterOn M Cube.Condition.{u}) (τ : Ordinal.{u}) (F : SetObj.{u}) :=
  F ∈ extension H ∧ SetFunction (dom M τ) (extension H) F

def Selection (M : Hull.{u}) (τ : Ordinal.{u}) :=
  ∀ L : W.{u}, Own M L →
    Own M (namedFamilyGraph (ordLabel τ) (fun i => item L i)) ∧
    ∀ i : τ.ToType, Has M i → Own M (item L i)

theorem selection (τ : Ordinal.{u}) : ∀ᶠ M in club, Selection M τ :=
  IU1794.Extension.diagonal fun L =>
    (own (namedFamilyGraph (ordLabel τ) (fun i => item L i))).and
      (diagonalS fun i : τ.ToType => own (item L i))

variable (l : Linked H m)
include l

/-- An ordinary list has one name. Its values on every actual index are
read by that same name, including uniqueness on the full owned domain. -/
theorem readback_list (u : Axis M τ) (v : ListIn H τ F) :
    ∃ L, OrdList G τ L ∧ F.Equiv (read H L) := by
  obtain ⟨L,o,e⟩ := (l.toChart.range l.code l.read l.faithful F).mp v.1
  refine ⟨L,⟨o,fun i hi => ?_⟩,e⟩
  have h := v.2.2 _ ((dom_spans M τ).mem ⟨i,hi⟩)
  obtain ⟨x,hx,p⟩ := h.1
  obtain ⟨y,hy,r⟩ := (l.toChart.range l.code l.read l.faithful x).mp hx
  have a : pairSet (idx M i) (read H y) ∈ F :=
    (PSet.Mem.congr_left (pairSet_congr (.refl _) r)).mp p
  refine ⟨y,hy,(ordinal_at l u hi o hy).mp ((PSet.Mem.congr_right e).mp a),fun z hz s => ?_⟩
  exact (equal l hy hz).mp (h.2 _ (inside l hy) _ (inside l hz) a
    ((PSet.Mem.congr_right e).mpr ((ordinal_at l u hi o hz).mpr s)))

/-- Remove any material outside the designated ordinal keys before
claiming that the upper list is an ordinary set function. -/
theorem project_list (u : Axis M τ) (k : Selection M τ) (v : OrdList G τ L) :
    ∃ F, ListIn H τ F ∧ ∀ i : τ.ToType, Has M i → ∀ D, Names M D →
      (GroupEntry G L i D ↔ pairSet (idx M i) (read H (pack D)) ∈ F) := by
  obtain ⟨o,w⟩ := k L v.1
  have e := ordinal_edges l u (fun i => item L i) w
  refine ⟨_,⟨inside l o,e.function (dom_spans M τ) (key_distinct l u)
    (fun i => inside l (w _ i.property))⟩,fun i hi D n => ?_⟩
  obtain ⟨y,_,py,b⟩ := v.2 i hi
  have hit : G.holds (itemAt L i (item L i)) :=
    G.mono ((le_iSup (itemAt L i) y).trans_eq (maximizer L i).choose_spec.symm) py
  have s := b _ (w i hi) hit
  rw [e.read (key_distinct l u) ⟨i,hi⟩,equal l n.packaged (w i hi)]
  constructor
  · rintro ⟨x,hx,p,r⟩
    exact r.symm.trans ((b _ hx p).symm.trans s)
  · intro h
    exact ⟨_,w i hi,hit,h.symm⟩

end IU1796.OrdinaryGroups
