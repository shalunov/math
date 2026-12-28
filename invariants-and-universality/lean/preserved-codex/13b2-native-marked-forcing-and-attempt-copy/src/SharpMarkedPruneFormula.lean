import SharpMarkedCertificateLocal
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}

def sharpBNameEntry (P L q a x : Nat) : SharpBoundedFormula :=
  .someMem P ((sharpBAtPair (L+1) (q+1) 0).and (sharpBAtPair (x+1) (a+1) 0))

theorem sharp_bname_entry_sat (M : Presentation O) (s : Nat → V.obj)
    (P L q a x : Nat) (p₀ : s P = M.carrier) (l₀ : s L = M.edges) :
    (sharpBNameEntry P L q a x).sat V s ↔ IU11121.Forcing.Entry O (s q) (s a) (s x) := by
  unfold sharpBNameEntry IU11121.Forcing.Entry
  rw [SharpBoundedFormula.sat_someMem]
  refine exists_congr fun t => ?_
  rw [SharpBoundedFormula.sat_and,sharp_bat_pair_sat,sharp_bat_pair_sat]
  change (V.mem t (s P) ∧ V.atPair (s L) (s q) t ∧ V.atPair (s x) (s a) t) ↔
    IU11121.Forcing.Refines O (s q) t ∧ V.atPair (s x) (s a) t
  rw [p₀,l₀,M.valid,M.edge]
  exact ⟨fun h => ⟨h.2.1,h.2.2⟩,fun h => ⟨h.1.2.1,h⟩⟩

def sharpBTaggedRow (J C r a b : Nat) : SharpBoundedFormula :=
  .someMem J ((sharpBOrdered 0 (a+1) (b+1)).and (sharpBAtPair (C+1) (r+1) 0))

theorem sharp_btagged_row_sat (s : Nat → V.obj) (J C r a b : Nat) {U : V.obj}
    (prod : V.Product U U (s J)) (au : V.mem (s a) U) (bu : V.mem (s b) U) :
    (sharpBTaggedRow J C r a b).sat V s ↔ V.atPair (s C) (s r) (V.ordered (s a) (s b)) := by
  unfold sharpBTaggedRow
  rw [SharpBoundedFormula.sat_someMem]
  constructor
  · rintro ⟨z,_,h⟩
    obtain ⟨eq,row⟩ := (SharpBoundedFormula.sat_and _ _ _).mp h
    have h' := (sharp_bordered_sat _ _ _ _).mp eq
    exact h' ▸ (sharp_bat_pair_sat (push z s) (C+1) (r+1) 0).mp row
  · intro h
    exact ⟨_,(prod _).mpr ⟨_,_,au,bu,rfl⟩,(SharpBoundedFormula.sat_and _ _ _).mpr
      ⟨(sharp_bordered_sat _ _ _ _).mpr rfl,(sharp_bat_pair_sat (push _ s) (C+1) (r+1) 0).mpr h⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
