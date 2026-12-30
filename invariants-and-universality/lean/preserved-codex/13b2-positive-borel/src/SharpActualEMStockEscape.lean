import SharpActualEMTestPoint
import SharpActualEMNewEntry
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v I Z Y σ τ L M : V.obj} {G : SharpEMDecoder V}

/-- Read the stock at any eligible limit height, using prescribed
presentations of the lower and upper cut frames. -/
theorem SharpEMBoundedTest.return_at (test : SharpEMBoundedTest G A γ k v I Z)
    {i K O C E S W Q D F T : V.obj} (ik : V.mem i k) (gi : V.mem γ i)
    (lim : ¬ ∃ z, V.mem z i ∧ i = V.succ z)
    (h : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A v W Q D F T) :
    V.mem i I ↔ sharpEMNegativeClosed G K W Q T := by
  obtain ⟨_,_,_,_,_,_,base,ranks,read,_⟩ := test.data
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := sharp_actual_em_cut_unique base g
  have iv := g.1.1.1 _ test.above _ ik
  rw [read i,ranks.iff_successor h g iv lim]
  exact ⟨fun a => a.2.2,fun a => ⟨ik,gi,a⟩⟩

/-- The least word point omitted from the stock gives an escaping
selector value in every presentation of the two cuts. Its first bad
input level is a successor and the assignment uses a new entry. -/
theorem SharpEMBoundedTest.stock_escape (test : SharpEMBoundedTest G A γ k v I Z)
    (facts : SharpEMCandidateFacts V A γ (sharpEMWordWitness V γ σ τ L M))
    (pv : sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L M) v)
    (low : ∀ i, V.mem i Y ↔ sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L M) i ∧ V.mem i k)
    (bad : ¬ sharpEMReturns G A (sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L M))) :
    ∃ i, V.mem i Y ∧ ¬ V.mem i I ∧
      (∀ r, V.mem r i → sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L M) r → V.mem r I) ∧
      ∀ K O C E S W Q D F T,
        sharpEMCutFrame V A i K O C E S → sharpEMCutFrame V A v W Q D F T →
        ∃ c b X U p d a y, V.mem b i ∧ V.mem c b ∧ b = V.succ c ∧
          relativeLast V (sharpMarkedDefBase V A) b X ∧
          relativeLast V (sharpMarkedDefBase V A) c U ∧
          (∀ z B, V.mem z b → relativeLast V (sharpMarkedDefBase V A) z B →
            sharpEMDepthRows G B K W Q T) ∧
          V.mem p G.C ∧ V.mem d G.C ∧ V.atPair G.Bdy p d ∧ V.Map a V.omega X ∧
          sharpEMLeastFailure V W Q T d a y ∧ ¬ V.mem y K ∧
          ∃ h, V.mem h V.omega ∧ ¬ V.mem (V.app a h) U := by
  obtain ⟨N,cut⟩ := V.cut Y (V.env I) (fun s => ¬ V.mem (s 0) (s 1)) (by int16410)
  change ∀ i, V.mem i N ↔ V.mem i Y ∧ ¬ V.mem i I at cut
  have ne : N ≠ V.empty := by
    intro e
    apply bad
    apply (test.point facts pv low).1.mpr
    intro i iy
    exact Classical.byContradiction fun no => V.laws.empty_spec i (e ▸ (cut i).mpr ⟨iy,no⟩)
  obtain ⟨i,ni,least⟩ := V.laws.foundation N ne
  obtain ⟨iy,out⟩ := (cut i).mp ni
  obtain ⟨pi,ik⟩ := (low i).mp iy
  obtain ⟨_,gi,lim⟩ := facts.points _ pi
  refine ⟨i,iy,out,?_,?_⟩
  · intro r ri pr
    have ry := (low r).mpr ⟨pr,test.bound.ord.1 _ ik _ ri⟩
    exact Classical.byContradiction fun no => least _ ri ((cut r).mpr ⟨ry,no⟩)
  intro K O C E S W Q D F T h g
  exact sharp_actual_em_new_entry G h g (g.1.1.1 _ test.above _ ik) lim
    (fun closed => out ((test.return_at ik gi lim h g).mpr closed))

end IU13B2.Dyadic.InternalTree.Loom
