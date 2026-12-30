import SharpActualEMTupleSlice
import SharpActualEMTupleExtract
import SharpActualEMTupleReindex
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {F A L δ D v u z : V.obj}

/-- Preserve the size of the fiber in taking its actual image at z. -/
theorem sharp_actual_em_tuple_image (oδ : V.Ordinal δ) (fm : V.Map F δ D)
    (zv : V.mem z v) (large : ¬ V.AtMost A L) (sub : V.sub A δ)
    (maps : ∀ r, V.mem r δ → V.Map (V.app F r) v u)
    (inc : ∀ r t, V.mem r δ → V.mem t δ → V.mem r t →
      V.mem (V.app (V.app F r) z) (V.app (V.app F t) z)) :
    ∃ X, (¬ V.AtMost X L) ∧ ∀ x, V.mem x X ↔ ∃ r, V.mem r A ∧ V.app (V.app F r) z = x := by
  let p (r x : V.obj) := ∃ g, V.atPair F r g ∧ V.atPair g z x
  have read (r x : V.obj) (ra : V.mem r A) : p r x ↔ V.app (V.app F r) z = x := by
    have m := maps _ (sub _ ra)
    constructor
    · rintro ⟨g,rg,gx⟩
      rw [← map_at fm rg] at gx
      exact map_at m gx
    · rintro rfl
      exact ⟨_,(fm.2 _ (sub _ ra)).2,(m.2 _ zv).2⟩
  obtain ⟨X,cut⟩ := V.cut u (push A (push F (V.env z)))
    (fun s => ∃ r g, V.mem r (s 1) ∧ V.atPair (s 2) r g ∧ V.atPair g (s 3) (s 0)) (by int16410)
  have spec (x : V.obj) : V.mem x X ↔ ∃ r, V.mem r A ∧ V.app (V.app F r) z = x := by
    rw [cut]
    constructor
    · rintro ⟨_,r,g,ra,rg,gx⟩
      exact ⟨r,ra,(read _ _ ra).mp ⟨g,rg,gx⟩⟩
    · rintro ⟨r,ra,rfl⟩
      obtain ⟨g,rg,gx⟩ := (read _ _ ra).mpr rfl
      exact ⟨((maps _ (sub _ ra)).2 _ zv).1,r,g,ra,rg,gx⟩
  refine ⟨X,fun xl => large (IU16410.ZFCModel.trans ?_ xl),spec⟩
  obtain ⟨R,h⟩ := V.relate A X (push F (V.env z))
    (fun s => ∃ g, V.atPair (s 2) (s 0) g ∧ V.atPair g (s 3) (s 1)) (by int16410)
  change V.Rel A X R p at h
  apply disjoint_codes h (fun r ra => ⟨_,(spec _).mpr ⟨r,ra,rfl⟩,(read _ _ ra).mpr rfl⟩)
  intro r t x ra ta _ rx tx
  have e := ((read _ _ ra).mp rx).trans ((read _ _ ta).mp tx).symm
  have rd := sub _ ra
  have td := sub _ ta
  rcases oδ.2.2 _ _ rd td with eq|rt|tr
  · exact eq
  · exact (not_self V _ (e ▸ inc _ _ rd td rt)).elim
  · exact (not_self V _ (e ▸ inc _ _ td rd tr)).elim

end IU13B2.Dyadic.InternalTree.Loom
