module
public import CharbonnelPullCharts14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Cell14
variable {P:Family} {n:ℕ} {J:Type}

def Chart.extInv (A:Chart P n) (w:Space (A.dim+1)):Space (n+1):=Local.put (w 0) (A.inv (Fin.tail w))
theorem Chart.ext_image (A:Chart P n):A.extInv '' cyl A.dom=cyl A.carrier := by
  ext w;constructor
  · rintro ⟨v,hv,rfl⟩;exact ⟨Fin.tail v,hv,rfl⟩
  rintro ⟨u,hu,eq⟩
  refine ⟨Local.put (w 0) u,hu,?_⟩
  change Local.put (w 0) (A.inv u)=w;rw [eq];exact Uniform.ManyCapture14.put_tail w

def Chart.cylinder (A:Chart P n) (H:Ops P) : Chart P (n+1) where
  dim:=A.dim+1
  le:=Nat.succ_le_succ A.le
  dom:=cyl A.dom
  op:=A.op.preimage cont_tail
  con:=preconnected_cyl A.con
  axis:=Fin.cases 0 (fun i=>(A.axis i).succ)
  inv:=A.extInv
  cont:=cont_put (continuous_apply 0).continuousOn (A.cont.comp cont_tail.continuousOn (fun _ h=>h))
  left:=fun w hw=>by
    funext i;cases i using Fin.cases with
    | zero=>rfl
    | succ l=>exact congrFun (A.left _ hw) l
  pos:=A.ext_image.symm ▸ pos_cyl H A.pos
  open_full:=fun e=>A.ext_image.symm ▸ (A.open_full (Nat.succ.inj e)).preimage cont_tail

theorem Chart.cyl_carrier (A:Chart P n) (H:Ops P) : (A.cylinder H).carrier=cyl A.carrier:=A.ext_image

def graphChart (U:Set (Space n)) (co:IsOpen U) (pc:IsPreconnected U) (h:Space n→ℝ)
    (c:ContinuousOn h U) (pos:P _ (graph U h)):Chart P (n+1) where
  dim:=n
  le:=Nat.le_succ n
  dom:=U
  op:=co
  con:=pc
  axis:=Fin.succ
  inv:=fun v=>Local.put (h v) v
  cont:=cont_put c continuous_id.continuousOn
  left:=fun _ _=>rfl
  pos:=pos
  open_full:=fun e=>(Nat.ne_of_lt (Nat.lt_succ_self n) e).elim

theorem Atlas.one (A:Chart P n) {W:Set (Space n)} {X:J→Set (Space n)} (e:A.carrier=W) (m:Match W X) :
    Atlas P W X := by
  refine ⟨1,fun _=>A,by rw [iUnion_const,e],fun _=>e.symm ▸ m⟩

theorem match_of_no_frontier {W:Set (Space n)} {X:J→Set (Space n)} (pc:IsPreconnected W)
    (avoid:∀j,Disjoint W (frontier (X j))) : Match W X := by
  classical
  intro j;by_cases yes:(W∩X j).Nonempty
  · left;intro z hz;by_contra! no
    obtain ⟨w,hf,hw⟩:=across_frontier pc yes ⟨z,hz,no⟩
    exact Set.disjoint_left.mp (avoid j) hw hf
  right;exact Set.disjoint_left.mpr fun z hz hm=>yes ⟨z,hz,hm⟩

/-- The graph of every sorted root may meet an input set nontrivially; we
recursively refine it. Only open bands inherit signs from frontier avoidance. -/
theorem refine_open_cylinder (H:Ops P) [Fintype J] {U:Set (Space n)} (op:IsOpen U) (con:IsPreconnected U)
    (X:J→Set (Space (n+1))) (px:∀j,P _ (X j)) (s:Sliced P U X) (ih:PartitionAt P n) :
    Atlas P (cyl U) X := by
  obtain ⟨k,V,union,info⟩:=s
  apply Atlas.collect V union
  intro i;obtain ⟨pv,(⟨vo,vc,vf⟩|⟨h,hc,eq⟩)⟩:=info i
  · apply Atlas.one (openChart (V i) pv vo vc) (by simp [Chart.carrier,openChart])
    exact match_of_no_frontier vc vf
  rw [eq] at pv ⊢
  exact refine_chart H (graphChart U op con h hc pv) (Nat.lt_succ_self _) ih X px

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Cell14
end
