import LeastDiagram1796

noncomputable section
namespace IU1796.WordHost
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension UniformSpace
open FixedCardinal FixedCardinal.SectionHost IU1796.Selector
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}}

open IU1796.Groups
variable {a : Ordinal.{u}}

def itemAt (L : W.{u}) (i : a.ToType) (x : W.{u}) :=
  mem (pair (check (ordLabel a i)) x) L

theorem maximizer (L : W.{u}) (i : a.ToType) :
    ∃ y, itemAt L i y = ⨆ x, itemAt L i x := by
  apply Raw.maximum
  intro x y
  exact (le_inf (pair_congr (le_top.trans (beq_refl _).ge) inf_le_left) inf_le_right).trans
    (mem_congr_item _ _ _)

def item (L : W.{u}) (i : a.ToType) := (maximizer L i).choose

def OrdList (G : Generic M C.{u}) (a : Ordinal.{u}) (L : W.{u}) :=
  Own M L ∧ ∀ i : a.ToType, Has M i →
    ∃ y, Own M y ∧ G.holds (itemAt L i y) ∧ ∀ z, Own M z → G.holds (itemAt L i z) → Same G y z

def ChangeKeys (G : Generic M C.{u}) (a : Ordinal.{u}) :=
  (∀ L, OrdList G a L → ∃ U : W.{u}, Own M U ∧ IU1794.Extension.Reads G a.ToType U ∧
    ∀ i : a.ToType, Has M i → ∀ x, Own M x → G.holds (itemAt L i x) → Same G (Raw.read U i) x) ∧
  ∀ U : W.{u}, Own M U → ∃ L, OrdList G a L ∧
    ∀ i : a.ToType, Has M i → G.holds (itemAt L i (Raw.read U i)) ∧ Own M (Raw.read U i)

theorem change_keys (a : Ordinal.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ChangeKeys G a := by
  let r (L : W.{u}) := IU1631.graph fun i : a.ToType => item L i
  let d (U : W.{u}) := namedFamilyGraph (ordLabel a) fun i => Raw.read U i
  filter_upwards [diagonal fun L : W.{u} => (own (r L)).and
    (((truth_reads a.ToType (r L)).yes (Raw.family_graph fun i => item L i).1).and
      (diagonalS fun i : a.ToType => own (item L i))),
    diagonal fun U : W.{u} => own (d U),read_values (B := C.{u}) a.ToType]
    with M rv dv v G
  constructor
  · intro L t
    obtain ⟨o,s,w⟩ := rv L t.1
    refine ⟨_,o,s G,fun i hi x hx p => ?_⟩
    obtain ⟨y,_,py,u⟩ := t.2 i hi
    have hit : G.holds (itemAt L i (item L i)) :=
      G.mono ((le_iSup (itemAt L i) y).trans_eq (maximizer L i).choose_spec.symm) py
    have same : Same G (Raw.read (r L) i) (item L i) :=
      G.mono (IU1631.graph_read (fun j => item L j) i).ge G.top
    exact same.trans ((u _ (w i hi) hit).symm.trans (u _ hx p))
  · intro U o
    have e (i : a.ToType) (y) : G.holds (itemAt (d U) i y) ↔ Same G y (Raw.read U i) := by
      unfold itemAt d
      rw [namedFamilyGraph_read _ _ (ordLabel_inj _)]
    have k (i : a.ToType) (hi : Has M i) :=
      And.intro ((e i _).mpr (reflexive _ _)) (v _ o _ hi).1
    exact ⟨d U,⟨dv _ o,fun i hi => ⟨_,(k i hi).2,(k i hi).1,fun x _ h => ((e i x).mp h).symm⟩⟩,k⟩

def AllKeys (G : Generic M C.{u}) :=
  ChangeKeys G (2 ^ K : Cardinal.{u}).ord ∧ ∀ j : Places.{u}, Has M j → ChangeKeys G j.toOrd.val

theorem all_keys : ∀ᶠ M in club, ∀ G : Generic M C.{u}, AllKeys G := by
  filter_upwards [change_keys (2 ^ K : Cardinal.{u}).ord,diagonalS fun j : Places.{u} =>
    change_keys j.toOrd.val] with M m e G
  exact ⟨m G,fun j hj => e _ hj G⟩

end IU1796.WordHost
