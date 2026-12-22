module
public import ECCountPhysicalRowIdentity16
public import WeightedIntegratedGain16
@[expose] public section
noncomputable section
open Set Matrix Finset
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Fan
variable {n k m:ℕ}{V:Set (Point n)}
theorem selected_linear (s:Fin k↪Fin n)(a:Row k)(z:Vec n):
    lin (extendRow s a) z=lin a (fun j=>z (s j)):=by
  have hh:=congrFun (add_comp (fun _:Fin 1=>a) (selectRows s) z) 0
  change lin (extendRow s a) z=lin a (addMap (selectRows s) z) at hh
  exact hh.trans (congrArg (lin a) (funext fun i=>congrFun (add_one z) (s i)))
theorem printed_max {I:Type}[Fintype I][Nonempty I](w:WeightedContact V)
    (row:I→Row n)(s:Fin k↪Fin n)(S:Finset (Row k))(ne:S.Nonempty)(eq:Set.range row=extendRow s '' (↑S:Set (Row k)))
    (x:Vec 2):
   newtonMax S ne (selectedSignal w s 0 x)=Finset.univ.sup' Finset.univ_nonempty (fun i=>(lin (row i) (sheet w x)).re):=by
  apply le_antisymm
  · apply Finset.sup'_le;intro a am
    obtain ⟨i,ei⟩:=eq.ge (show extendRow s a∈extendRow s '' (↑S:Set (Row k)) from ⟨a,am,rfl⟩)
    exact (show (lin a (selectedSignal w s 0 x)).re=(lin (row i) (sheet w x)).re by rw [ei,selected_linear];rfl).le.trans (Finset.le_sup' (fun i=>(lin (row i) (sheet w x)).re) (Finset.mem_univ i))
  · apply Finset.sup'_le;intro i _
    obtain ⟨a,am,eqr⟩:=eq.le (Set.mem_range_self i)
    rw [←eqr,selected_linear]
    exact Finset.le_sup' (fun a=>(lin a (selectedSignal w s 0 x)).re) am
theorem printed_height_bound {I:Type}[Fintype I][Nonempty I](w:WeightedContact V)
    (row:I→Row n)(s:Fin k↪Fin n)(S:Finset (Row k))(ne:S.Nonempty)(eq:Set.range row=extendRow s '' (↑S:Set (Row k)))
    {ε:ℝ}(ep:0<ε)(x:Vec 2):
    0≤localHeight w row ε x-newtonMax S ne (selectedSignal w s 0 x) ∧
    localHeight w row ε x-newtonMax S ne (selectedSignal w s 0 x)≤ε*Real.log (Fintype.card I):=by
  rw [printed_max w row s S ne eq x]
  obtain ⟨i,im,ei⟩:=Finset.exists_mem_eq_sup' (s:=Finset.univ) Finset.univ_nonempty (fun i=>(lin (row i) (sheet w x)).re)
  have bd:=potential_bounds (imaginary (rotRows row)) ep (sheet w x) i (fun j=>by simp only [rot_read];rw [←ei];exact Finset.le_sup' (fun i=>(lin (row i) (sheet w x)).re) (Finset.mem_univ j))
  change 0≤potential (imaginary (rotRows row)) ε (sheet w x)-_ ∧ potential (imaginary (rotRows row)) ε (sheet w x)-_≤_
  simp only [rot_read] at bd
  rw [ei]
  exact ⟨sub_nonneg.mpr bd.1,by linarith [bd.2]⟩
end EAC.ResultI.Weighted15.Block16
end
