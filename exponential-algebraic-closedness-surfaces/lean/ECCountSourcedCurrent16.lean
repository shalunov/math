module
public import ECCountRetainedServed16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Topology Metric Real MeasureTheory Matrix
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 Block16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {n k b:ℕ}{V:Set (Point n)}{req:Point n→Prop}
theorem original_frame_rows (w:WeightedContact V)(η:(Fin k⊕Fin b)≃Fin n)(eq:Set.range (leftPick η)=w.slow):
    let A:=selectRows (leftPick η)*w.U;let C:=selectRows (rightPick η)*w.U
    Indep A ∧ Sat A ∧Indep (Fin.append A C) ∧(∀i,scaleWeights w (rightPick η i)=w.b) ∧
    ∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a:=by
  intro A C
  have split:=complement_blocks A (w.H*(selectRows (leftPick η))ᵀ) C (w.H*(selectRows (rightPick η))ᵀ) (split_counts η) (in_split w.U w.H w.left η)
  let e:Fin (k+b)↪Fin n:=(finSumFinEquiv.symm.trans η).toEmbedding
  have eq':Fin.append A C=selectRows e*w.U:=by
    funext i;refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · apply (Fin.append_left A C j).trans;dsimp only [A];rw [select_mul,select_mul];change w.U (η (.inl j))=w.U (η (finSumFinEquiv.symm (Fin.castAdd b j)));simp
    · apply (Fin.append_right A C j).trans;dsimp only [C];rw [select_mul,select_mul];change w.U (η (.inr j))=w.U (η (finSumFinEquiv.symm (Fin.natAdd k j)));simp
  refine ⟨row_inherit _ w.U w.H w.right,⟨_,split.1⟩,eq' ▸ row_inherit e w.U w.H w.right,?_,?_⟩
  · intro i;have h:rightPick η i∈(Set.range (leftPick η))ᶜ:=(right_comp η) ▸ mem_range_self i
    rw [eq] at h;simp [scaleWeights,show rightPick η i∉w.slow from h]
  · intro i j ne;change (selectRows (leftPick η)*w.U*w.H) i j≠0 at ne
    rw [Matrix.mul_assoc,w.right,Matrix.mul_one] at ne
    have ij:leftPick η i=j:=by by_contra h;exact ne (by change (1:Rows n n) (leftPick η i) j=0;simp [h])
    have jm:j∈w.slow:=eq ▸ ⟨i,ij⟩
    simp [scaleWeights,jm]
theorem sourced_current_caller (sf:Surface V)(st:Strict V)(w:WeightedContact V)(wb:w.onBase)
    (src:SourcedPair V req w.U w.P w.Q):
    ∃(K:Type)(_:Field K)(_:Algebra ℂ K)(q:(Point n→ℂ)→ₐ[ℂ]K)(hq:Generic V q)(k b:ℕ)(η:(Fin k⊕Fin b)≃Fin n),
    let e:=leftPick η;let g:=rightPick η;let A:=selectRows e*w.U;let C:=selectRows g*w.U
    Set.range e=w.slow ∧0<k ∧ k<n ∧ AtLeast V (EAC.joint A) (k+1) ∧(¬AtLeast V (EAC.joint A) (k+2)) ∧
    ∃(F:LaurentRing (slowField q (noneRows n)) k)(G:LaurentRing (slowField q A) b)
      (L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)(M:PhysicalGenerator hq sf.1.1 A C G),
    Prime F ∧ Prime G ∧(∀T,relativeEval hq sf.1.1 (noneRows n) A T=0↔F∣T) ∧ (∀T,relativeEval hq sf.1.1 A C T=0↔G∣T) ∧
    (∀p:Point n,Torus p.2→blockRead w.P (pairMap w.U p)=physicalCut (noneRows n) A L.eqn p) ∧
    (∀p:Point n,Torus p.2→blockRead w.Q (pairMap w.U p)=physicalCut A C M.eqn p) ∧
    ∀v:Fin 2→ℝ,imagCenter v∈w.O→CodedPuncturedAt (jointPhysical w) (Freeze15.center v)→∃r:ℝ,0<r ∧
    ∀s:ℝ,0<s→s≤r→firstControl (q:=q) w A (fixedMark w A (rawSlow A L.eqn)) v s→
    keptPositive w v A C L.eqn M.eqn s→Served V req:=by
  obtain ⟨guard,K,_,_,q,hq,hc,k,b,η,H,bank⟩:=src
  dsimp only at bank
  obtain ⟨es,rt,lt,kp,kn,lo,hi,F,G,pf,pg,kf,kg,L,M,readF,readG⟩:=bank
  obtain ⟨ai,sat,ab,wt,order⟩:=original_frame_rows w η es
  let A:=selectRows (leftPick η)*w.U
  let C:=selectRows (rightPick η)*w.U
  refine ⟨K,inferInstance,inferInstance,q,hq,k,b,η,es,kp,kn,lo,hi,F,G,L,M,pf,pg,kf,kg,readF,readG,?_⟩
  intro v vi code
  obtain ⟨r,rp,negative⟩:=original_exclusion_small hq sf st w wb v vi A (H*(selectRows (leftPick η))ᵀ)
    (rightPick η) (H*(selectRows (rightPick η))ᵀ) wt ai sat kp kn lo hi L pf kf order code (in_split w.U H lt η) ab M pg kg
  obtain ⟨u,up,serve⟩:=retained_positive_serves hq sf w wb v vi A C L kf order M.eqn guard readF readG
  exact ⟨min r u,lt_min rp up,fun s sp le old=>serve s sp (le.trans (min_le_right ..)) (negative s sp (le.trans (min_le_left ..)) old)⟩
end EAC.ResultI.Weighted15.Divisor16
end
