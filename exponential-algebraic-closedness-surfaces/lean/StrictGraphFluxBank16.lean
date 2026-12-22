module
public import StrictChamberWalls16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.Tropical
variable {E F I J:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J]
abbrev Occupied (c:I→J→ℕ):={ij:I×J//0<c ij.1 ij.2}
def graphBank (C:I→Cell F) (p:E→L[ℝ]F) (g:J→F→L[ℝ]E) (inv:∀j x,p (g j x)=x)
    (c:I→J→ℕ)(i:Occupied c):Cell E:=(C i.val.1).graph p (g i.val.2) (inv i.val.2)

def chamberFlux (g:J→F→L[ℝ]E)(c:J→ℕ)(o u:F)(z:E):E:=
  ∑j,if g j o=z then (c j:ℝ)•g j u else 0

theorem flux_as_occupied (g:J→F→L[ℝ]E)(c:J→ℕ)(o u:F)(z:E):
    chamberFlux g c o u z=∑j:{j:J//0<c j ∧ g j o=z},(c j.val:ℝ)•g j.val u:=by
  classical
  let f (j:J):E:=if g j o=z then (c j:ℝ)•g j u else 0
  let P (j:J):Prop:=0<c j ∧ g j o=z
  change (∑j,f j)=_
  rw [←Fintype.sum_subtype_add_sum_subtype P f]
  have zero (j:{j:J//¬P j}):f j.val=0:=by
    by_cases eq:g j.val o=z
    · have cz:c j.val=0:=Nat.eq_zero_of_not_pos (fun pos=>j.property ⟨pos,eq⟩)
      simp [f,eq,cz]
    simp [f,eq]
  simp only [zero,Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl;intro j _;simp [f,j.property.2]

/-- An actual geometric wall certificate in the base, with the common
positive multiplicities and the conserved vector flux kept intact. -/
def WallFlux (C:I→Cell F)(g:J→F→L[ℝ]E)(c:I→J→ℕ):Prop:=
  ∀i y k,(C i).Wall y k→∃i' l o u,(C i').Wall y l ∧
    (C i).tangent k=(C i').tangent l ∧ (C i).a k u<0 ∧ (C i').a l (-u)<0 ∧
    (∀j j',g j o=g j' o→g j y=g j' y ∧ ∀v∈(C i).tangent k,g j v=g j' v) ∧
    ∀z,chamberFlux g (c i) o u z=chamberFlux g (c i') o u z

/-- Push physical chamber multiplicities to the actual irredundant tropical
cells. At a wall, only positively occupied sections occur in the balancing
list. Tangencies and the vector sum are exact, including multiple branches. -/
theorem balanced_graph_bank (C:I→Cell F) (p:E→L[ℝ]F) (g:J→F→L[ℝ]E) (inv:∀j x,p (g j x)=x)
    (c:I→J→ℕ)(full:∀i,(C i).S=⊤)(flux:WallFlux C g c):Balanced (graphBank C p g inv c):=by
  classical
  intro idx z k wz
  rcases idx with ⟨⟨i,b⟩,pos⟩
  change Fin (C i).m at k
  have here:=wz.1;change z∈((C i).graph p (g b) (inv b)).carrier at here
  rw [Cell.graph_carrier] at here;obtain ⟨y,mem,rfl⟩:=here
  have wall:=((C i).graph_wall p (g b) (inv b) y k).mp wz
  obtain ⟨i',l,o,u,wall',tan,n1,n2,sep,bal⟩:=flux i y k wall
  let S (i:I):= {j:J//0<c i j ∧ g j o=g b o}
  let T:=S i ⊕ S i'
  let cells:T→Occupied c:=Sum.elim (fun j:S i=>⟨(i,j.val),j.property.1⟩) (fun j:S i'=>⟨(i',j.val),j.property.1⟩)
  let plus (j:S i):E:=(c i j.val:ℝ)•g j.val u
  let minus (j:S i'):E:= -((c i' j.val:ℝ)•g j.val u)
  let vec:T→E:=Sum.elim plus minus
  let e:Fin (Fintype.card T)≃T:=(Fintype.equivFin T).symm
  refine ⟨_,cells ∘ e,vec ∘ e,?_,?_,?_⟩
  · simp only [Function.comp_apply]
    rw [Equiv.sum_comp e vec,Fintype.sum_sum_type]
    change (∑j:S i,plus j)+(∑j:S i',minus j)=0
    simp only [plus,minus,Finset.sum_neg_distrib,←sub_eq_add_neg,sub_eq_zero]
    simpa only [flux_as_occupied] using bal (g b o)
  · let j:S i:=⟨b,pos,rfl⟩
    exact ⟨e.symm (.inl j),by simp [cells,j]⟩
  intro r;change ∃l, (graphBank C p g inv c (cells (e r))).Wall (g b y) l ∧
    (graphBank C p g inv c (cells (e r))).tangent l=((C i).graph p (g b) (inv b)).tangent k ∧
    vec (e r)∈(graphBank C p g inv c (cells (e r))).S ∧ (graphBank C p g inv c (cells (e r))).a l (vec (e r))<0
  generalize e r=q;cases q with
  | inl j =>
    have se:=sep j.val b j.property.2
    refine ⟨k,?_,?_,?_,?_⟩
    · change ((C i).graph p (g j.val) (inv j.val)).Wall (g b y) k;rw [←se.1];exact ((C i).graph_wall ..).mpr wall
    · change ((C i).graph p (g j.val) (inv j.val)).tangent k=_;exact ((C i).graph_tangent p (g j.val) (inv j.val) k).trans ((Set.image_congr se.2).trans ((C i).graph_tangent p (g b) (inv b) k).symm)
    · refine ⟨(c i j.val:ℝ)•u,by rw [full];exact Submodule.mem_top,by simp [cells,vec,plus]⟩
    · change (C i).a k (p ((c i j.val:ℝ)•g j.val u))<0
      rw [map_smul,inv,map_smul,smul_eq_mul];exact mul_neg_of_pos_of_neg (by exact_mod_cast j.property.1) n1
  | inr j =>
    have se:=sep j.val b j.property.2
    refine ⟨l,?_,?_,?_,?_⟩
    · change ((C i').graph p (g j.val) (inv j.val)).Wall (g b y) l;rw [←se.1];exact ((C i').graph_wall ..).mpr wall'
    · change ((C i').graph p (g j.val) (inv j.val)).tangent l=_;rw [(C i').graph_tangent p (g j.val) (inv j.val) l,←tan,(C i).graph_tangent p (g b) (inv b) k];exact Set.image_congr se.2
    · refine ⟨-((c i' j.val:ℝ)•u),by rw [full];exact Submodule.mem_top,by simp [cells,vec,minus]⟩
    · change (C i').a l (p (-((c i' j.val:ℝ)•g j.val u)))<0
      rw [←smul_neg,←map_neg,map_smul,inv,map_smul,smul_eq_mul];exact mul_neg_of_pos_of_neg (by exact_mod_cast j.property.1) n2
end EAC.Tropical
end
