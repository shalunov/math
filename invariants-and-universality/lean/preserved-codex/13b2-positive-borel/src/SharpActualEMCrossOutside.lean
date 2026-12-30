import SharpActualEMCrossOrdinal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v σ L Y i j K O C E S W Q D F T a b c d U Z N P
  R n s t l p y x u : V.obj} {H : V.obj → Prop} {G : SharpEMDecoder V}

theorem sharp_actual_em_cross_outside (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A i K O C E S) (cut : sharpEMCutFrame V A v W Q D F T)
    (kw : V.sub K W) (ak : V.mem A K) (an : V.mem A N)
    (read : ∀ a, V.Map a V.omega K → (∀ h, V.mem h V.omega → V.mem (V.app a h) N) →
      ∀ c, V.mem c G.C → (V.atPair S c a ↔ V.atPair T c a))
    (pc : V.mem p G.C) (dc : V.mem d G.C) (pd : V.atPair G.Bdy p d)
    (am : V.Map a V.omega K) (yes : V.atPair S p a) (no : ¬ V.atPair T p a)
    (m : V.obj) (bound : sharpEMBodyBound V d m) :
    ∃ h, V.mem h m ∧ ¬ V.mem (V.app a h) N := by
  apply Classical.byContradiction
  intro none
  obtain ⟨J,inter⟩ := V.cut K (V.env N) (fun s => V.mem (s 0) (s 1)) (by int16410)
  change ∀ x, V.mem x J ↔ V.mem x K ∧ V.mem x N at inter
  obtain ⟨b,bm,ab⟩ := sharp_actual_em_range_trim bound.1 am ((inter _).mpr ⟨ak,an⟩)
    (fun h hm => (inter _).mpr ⟨(am.2 _ (V.omega_ord.1 _ bound.1 _ hm)).1,
      Classical.byContradiction fun n => none ⟨h,hm,n⟩⟩)
  have bk := sharp_em_map_widen bm (show V.sub J K from fun x xj => ((inter _).mp xj).1)
  have eq := read b bk (fun h hw => ((inter _).mp (bm.2 _ hw).1).2) p pc
  have same (X B E S : V.obj) (fr : sharpEMTicketFrame V A X B E S)
      (a' : V.Map a V.omega X) (b' : V.Map b V.omega X) :
      V.atPair S p a ↔ V.atPair S p b := by
    rw [sharp_actual_em_quantifier_clause G fr pc dc pd a',
      sharp_actual_em_quantifier_clause G fr pc dc pd b']
    have test := bound.2 _ _ _ _ _ _ _ fr a' b' ab
    exact forall_congr' fun x => imp_congr_right (test x)
  exact no ((same _ _ _ _ cut.2 (sharp_em_map_widen am kw) (sharp_em_map_widen bk kw)).mpr
    (eq.mp ((same _ _ _ _ f.2 am bk).mp yes)))

end IU13B2.Dyadic.InternalTree.Loom
