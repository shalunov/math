import IU13BNativeMSLegalChain

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem actual_incomplete_tower_yields_wellfounded_relation
    {k Q Y V S VS D VD d N R : M.obj}
    (ym : M.Map Y M.omega V) (sm : M.Map S M.omega VS) (dm : M.Map D M.omega VD)
    (dQ : M.Map d Q M.omega)
    (cut : ∀ j, M.mem j M.omega → NumberCut M Q d j (M.app S j))
    (labels : ∀ j a, M.mem j M.omega → (M.mem a (M.app Y j) ↔ M.Map a (M.app S j) k))
    (fail : ¬∃ A, M.Map A Q k ∧ TestSolution M D A M.omega)
    (shape : ∀ x, M.mem x N → ∃ i a, x = M.ordered i a ∧ LegalRankNode M Y D M.omega i a)
    (r : M.Rel N N R (LegalRankEdge M)) :
    InternallyWellFounded M N R := by
  classical
  by_contra bad
  obtain ⟨B,H,inc,hm,one⟩ := internal_descending_sequence bad
  have hm' : M.Map H M.omega N := ⟨hm.1,fun i iw => ⟨inc _ (hm.2 _ iw).1,(hm.2 _ iw).2⟩⟩
  obtain ⟨J,G,jm,ji,gm,legal,nested⟩ := actual_legal_descending_trace_extract ym hm' shape r one
  obtain ⟨C,_,cRead⟩ := internal_map_compose jm sm
  have stages i (iw : M.mem i M.omega) :
      M.sub (M.app C i) Q ∧ M.Map (M.app G i) (M.app C i) k := by
    rw [cRead _ iw]
    have v := jm.2 _ iw
    refine ⟨fun a aa => ((cut _ v.1 a).mp aa).1,?_⟩
    obtain ⟨V',yv,gV⟩ := (legal _ iw).2.1
    exact (labels _ _ v.1).mp ((map_at ym yv).symm ▸ gV)
  have cover a (aq : M.mem a Q) :
      ∃ j, M.mem j M.omega ∧ ∀ i, M.mem i M.omega →
        M.mem j (M.app J i) → M.mem a (M.app C i) := by
    have k := dQ.2 _ aq
    exact ⟨_,k.1,fun i iw e => (cRead _ iw).symm ▸
      ((cut _ (jm.2 _ iw).1 _).mpr ⟨aq,_,e,k.2⟩)⟩
  obtain ⟨A,am,meeting⟩ := legal_cofinal_chain_meets_all jm ji gm dm
    (fun i iw j h => (legal _ iw).2.2 _ ((M.mem_succ _ _).mp h))
    stages (fun j jw i ij => (nested _ jw _ ij).2) cover
  apply fail
  exact ⟨A,am,fun j jw => by
    obtain ⟨a,aa,aA⟩ := meeting _ jw
    exact ⟨_,a,(dm.2 _ jw).2,aa,aA⟩⟩

end IU13B1.Large
