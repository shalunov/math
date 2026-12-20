module
public import SKCloneGroupSiteLogCap
public import SKCloneTrueSiteFactor
public import SKTNumStep

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {n m b l : ℕ} {J V : Type} [Fintype J] [Fintype V]

/-- A level-dependent actual vector Gaussian increment, with one
vector at each physical site. The increment may use a common
one-dimensional driver below the split and d independent drivers
above it, without changing leaf labels or their clock. -/
def cloneGroupTrail (L : ℕ→(J→ℝ)→(V→ℝ)) (c : LeafCode m)
    (z : J×Wind m l→ℝ) (j : Fin m) : V→ℝ :=
  ∑ t : Fin l,L t (fun a=>z (a,(t,leafCut c j (t.val+1))))

set_option linter.unusedSectionVars false in
theorem clone_group_trail_graft (L : ℕ→(J→ℝ)→(V→ℝ))
    (c : LeafCode m) (z : J×Wind (b*m) (l+1)→ℝ) (i : Fin b) (j : Fin m) :
    cloneGroupTrail L (graftCode b c) z (twig m i j) =
      L 0 (fun a=>z (a,(0,twigKeys m i))) +
        cloneGroupTrail (fun t=>L (t+1)) c (fun w=>z (w.1,twigTail i w.2)) j := by
  simp only [cloneGroupTrail,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ]
  rw [graft_first]
  congr 1
  exact Finset.sum_congr rfl fun t _=>by rw [graft_cut];rfl

def cloneGroupTreeNum (L : ℕ→(J→ℝ)→(V→ℝ)) (F : (V→ℝ)→ℝ) (c : LeafCode m)
    (x : Fin n→V→ℝ) (z : (Fin n×J)×Wind m l→ℝ) : ℝ :=
  logPool (fun j=>∑ i,F (x i+cloneGroupTrail L c (fun w=>z ((i,w.1),w.2)) j))

def cloneGroupGraftIndex (i : Fin b) :
    (Fin n×J) ⊕ ((Fin n×J)×Wind m l) → (Fin n×J)×Wind (b*m) (l+1)
  | .inl a => (a,0,twigKeys m i)
  | .inr (a,e) => (a,twigTail i e)

set_option linter.unusedSectionVars false in
theorem clone_group_graft_index_injective (i : Fin b) :
    Function.Injective (@cloneGroupGraftIndex n m b l J i) := by
  rintro (a|⟨a,t,S⟩) (a'|⟨a',t',S'⟩) <;>
    simp [cloneGroupGraftIndex,twigTail,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _),
      (Finset.map_injective (twig m i)).eq_iff]

def cloneGroupGraftDraw (i : Fin b) (z : (Fin n×J)×Wind (b*m) (l+1)→ℝ) :
    (Fin n→J→ℝ) × ((Fin n×J)×Wind m l→ℝ) :=
  ((fun a j=>z ((a,j),0,twigKeys m i)),fun y=>z (y.1,twigTail i y.2))

theorem clone_group_graft_draw_law (i : Fin b) :
    MeasurePreserving (@cloneGroupGraftDraw n m b l J i)
      (white ((Fin n×J)×Wind (b*m) (l+1)))
      ((Measure.pi (fun _ : Fin n=>white J)).prod (white ((Fin n×J)×Wind m l))) := by
  have hG : MeasurePreserving
      (cloneMatrixFlatten (I:=Fin n) (R:=J) (Ω:=ℝ))
      (Measure.pi (fun _ : Fin n=>white J)) (white (Fin n×J)) :=
    ⟨cloneMatrixFlatten.measurable,clone_matrix_flatten_product (μ:=gaussianReal 0 1)⟩
  have h := (white_pair (Fin n×J) ((Fin n×J)×Wind m l)).comp
      (white_crop (clone_group_graft_index_injective (n:=n) (m:=m) (l:=l) (J:=J) i))
  exact ((MeasurePreserving.symm cloneMatrixFlatten hG).prod (MeasurePreserving.id _)).comp h

def cloneGroupTreeMove (L : ℕ→(J→ℝ)→(V→ℝ)) (F : (V→ℝ)→ℝ) (c : LeafCode m)
    (x : Fin n→V→ℝ) (z : (Fin n→J→ℝ)×((Fin n×J)×Wind m l→ℝ)) : ℝ :=
  cloneGroupTreeNum (fun t=>L (t+1)) F c (fun i=>x i+L 0 (z.1 i)) z.2

theorem clone_group_num_graft [NeZero m] [NeZero b] (L : ℕ→(J→ℝ)→(V→ℝ))
    (F : (V→ℝ)→ℝ) (c : LeafCode m) (x : Fin n→V→ℝ)
    (z : (Fin n×J)×Wind (b*m) (l+1)→ℝ) :
    cloneGroupTreeNum L F (graftCode b c) x z =
      logPool (fun i : Fin b=>cloneGroupTreeMove L F c x (cloneGroupGraftDraw i z)) := by
  unfold cloneGroupTreeNum
  rw [pool_tree]
  simp only [cloneGroupTreeMove,cloneGroupTreeNum,clone_group_trail_graft,cloneGroupGraftDraw,add_assoc]

/-- Exact one-level group-tree price. The scalar-only regular-tree
proof's use of independent sites is valid for this coupled
replica-vector site continuation; powers below and above the split
may be chosen separately in the subsequent tree induction. -/
theorem clone_group_num_tree_step [NeZero m] [NeZero b] (L : ℕ→(J→ℝ)→(V→ℝ))
    (F G : (V→ℝ)→ℝ) (c : LeafCode m) (x : Fin n→V→ℝ)
    {p d B : ℝ} (hp : 0≤p) (hd : p≤d) (h1 : d≤1) (h0 : d=0→b=1)
    (hStep : ∀ i,lightLog (white J) (fun z=>G (x i+L 0 z)))
    (hMove : lightLog ((Measure.pi (fun _ : Fin n=>white J)).prod (white ((Fin n×J)×Wind m l)))
      (cloneGroupTreeMove L F c x))
    (hPrev : ∀ y : Fin n→V→ℝ,logCap (white ((Fin n×J)×Wind m l)) d
      (cloneGroupTreeNum (fun t=>L (t+1)) F c y) ((∑ i,G (y i))+B)) :
    logCap (white ((Fin n×J)×Wind (b*m) (l+1))) p
      (cloneGroupTreeNum L F (graftCode b c) x)
      (((∑ i,logDraw (white J) d (fun z=>G (x i+L 0 z)))+B)+Real.log b/d) := by
  have h := clone_group_site_log_cap (white J) (white ((Fin n×J)×Wind m l))
    (fun i z=>G (x i+L 0 z)) hStep d B hMove (fun z=>hPrev (fun i=>x i+L 0 (z i)))
  rw [show cloneGroupTreeNum L F (graftCode b c) x =
    (fun z=>logPool (fun i : Fin b=>cloneGroupTreeMove L F c x (cloneGroupGraftDraw i z)))
    from funext (clone_group_num_graft L F c x)]
  exact tree_fraction (fun i=>light_pull (clone_group_graft_draw_law i) hMove)
    (fun i=>cap_pull (clone_group_graft_draw_law i) hMove h) hp hd h1 h0

end SK
end
end
#print axioms SK.clone_group_trail_graft
#print axioms SK.clone_group_num_graft
#print axioms SK.clone_group_num_tree_step
