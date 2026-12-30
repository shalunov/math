import SharpActualEMRangeZero
import SharpActualEMRangeStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ σ τ L M i j u t U X K P r : V.obj}
  {w : Nat → V.obj} {H : V.obj → Prop}
variable {k v Y d n R O C E S Z B F T a : V.obj}


/-- Compare all assignments with an arbitrary internally finite
prefix in the named carrier. At the predecessor of a least bad
length the comparison applies to every code, in particular the
guarded extension of the disputed one. -/
theorem SharpEMRealizationTest.range_transfer (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V)
    (low : sharpEMRealizingLevel V A γ σ σ L L i u U)
    (high : sharpEMRealizingLevel V A γ σ σ L L j t X)
    (ki : relativeLast V (sharpMarkedDefBase V A) i K)
    (rj : relativeLast V (sharpMarkedDefBase V A) j R)
    (f : sharpEMCutFrame V A u U O C E S) (g : sharpEMCutFrame V A t X Z B F T)
    (nw : V.mem n V.omega) :
    ∀ c, V.mem c G.C → (sharpEMRangeAll V K i A n U S c ↔ sharpEMRangeAll V R j A n X T c) := by
  obtain ⟨D,read⟩ := sharp_actual_em_range_bad V K i A U S R j X T G.C
  apply Classical.byContradiction
  intro no
  obtain ⟨m,md,min⟩ := V.laws.foundation D (nonempty_set ((read n).mpr ⟨nw,no⟩))
  obtain ⟨mw,bad⟩ := (read m).mp md
  apply bad
  intro c cc
  rcases V.pred _ mw with rfl|⟨l,lw,rfl⟩
  · exact sharp_actual_em_range_base low high f g K R
      ((sharp_actual_em_internal_frame_codes G f.2).symm ▸ cc)
  obtain ⟨p,pc,test⟩ := q.range_step G cc lw
  have earlier : ∀ b, V.mem b G.C →
      (sharpEMRangeAll V K i A l U S b ↔ sharpEMRangeAll V R j A l X T b) :=
    Classical.byContradiction fun e => min _ ((V.mem_succ _ _).mpr (.inr rfl))
      ((read _).mpr ⟨lw,e⟩)
  exact (test _ _ _ _ _ _ _ _ low ki f).symm.trans
    ((earlier p pc).trans (test _ _ _ _ _ _ _ _ high rj g))

end IU13B2.Dyadic.InternalTree.Loom
