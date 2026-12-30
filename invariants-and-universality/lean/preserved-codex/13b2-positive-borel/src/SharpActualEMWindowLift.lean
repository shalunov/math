import SharpActualEMWindow
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 27000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {J : V.obj → Prop}
  {A γ i j K O C E S U Q D F T b x y d Z : V.obj}

/-- Every assignment allowed by this window already takes values in the
smaller level. Internal truth transfer therefore applies to both assignments
without any bound on the length of the window. -/
theorem sharp_actual_em_window_lift (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) γ)
    (ji : J i) (jj : J j) (ij : V.mem i j)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j U Q D F T)
    (bi : V.mem b i) (xi : V.mem x i) (yi : V.mem y i) (zm : V.Map Z d i)
    (step : sharpEMWindowChange V A b x y d Z K C S) :
    sharpEMWindowChange V A b x y d Z U D T := by
  intro a e am em vary c cd
  obtain ⟨_,ak,ik,_⟩ := sharp_actual_em_history_mark ag f.1.1 (tail.ord _ ji).2
    (sharp_actual_em_order_last f.1.2)
  have inside (h : V.obj) (hw : V.mem h V.omega) :
      V.mem (V.app a h) K ∧ V.mem (V.app e h) K := by
    rcases vary h hw with ⟨eq,fix⟩|⟨ax,ey⟩
    · have ha : V.mem (V.app a h) K := by
        rcases fix with ha|hb|⟨l,ld,hl⟩
        · exact ha.symm ▸ ak
        · exact ik _ (f.1.1.1 _ bi _ hb)
        · exact hl.symm ▸ ik _ (zm.2 _ ld).1
      exact ⟨ha,eq ▸ ha⟩
    · exact ⟨ax.symm ▸ ik _ xi,ey.symm ▸ ik _ yi⟩
  have am' : V.Map a V.omega K :=
    ⟨am.1,fun h hw => ⟨(inside _ hw).1,(am.2 _ hw).2⟩⟩
  have em' : V.Map e V.omega K :=
    ⟨em.1,fun h hw => ⟨(inside _ hw).2,(em.2 _ hw).2⟩⟩
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  have dc := (sharp_actual_em_internal_frame_codes G g.2).trans
    (sharp_actual_em_internal_frame_codes G f.2).symm
  have cc : V.mem c C := dc ▸ cd
  have read := sharp_actual_em_tail_internal og ag tail ji jj ij f g
  exact (read _ _ cc ((sharp_actual_em_cut_stock f _).mpr am')).symm.trans
    ((step _ _ am' em' vary _ cc).trans (read _ _ cc ((sharp_actual_em_cut_stock f _).mpr em')))

/-- A change preserving all internal truth values preserves definedness
of the least-failure selector at every decoded quantifier. -/
theorem sharp_actual_em_window_selector (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A j U O C E S)
    (step : sharpEMWindowChange V A b x y d Z U C S) :
    ∀ a e, V.Map a V.omega U → V.Map e V.omega U →
      (∀ h, V.mem h V.omega →
        (V.app a h = V.app e h ∧ (V.app a h = A ∨ V.mem (V.app a h) b ∨
          ∃ l, V.mem l d ∧ V.app a h = V.app Z l)) ∨
        (V.app a h = x ∧ V.app e h = y)) →
      ∀ p q, V.mem p G.C → V.mem q G.C → V.atPair G.Bdy p q →
        ((∃ u, sharpEMLeastFailure V U O S q a u) ↔ ∃ v, sharpEMLeastFailure V U O S q e v) := by
  intro a e am em vary p q pc qc pq
  have cp : V.mem p C := (sharp_actual_em_internal_frame_codes G f.2).symm ▸ pc
  exact (sharp_actual_em_negative_domain G f pc qc pq am).trans
    ((not_congr (step a e am em vary p cp)).trans
      (sharp_actual_em_negative_domain G f pc qc pq em).symm)

end IU13B2.Dyadic.InternalTree.Loom
