module
public import ProjectiveEndsAffine16
public import ProjectiveMixedBoundary15
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Pivot15.Ends
variable {n:ℕ} {X:Type} [TopologicalSpace X]
def farImage (S:Set (Vec n))(j:Vec n→X)(r:ℝ):Set X:=j '' {x|x∈S∧r<‖x‖}
def atInfinity (S:Set (Vec n))(j:Vec n→X):Set X:=⋂r:ℝ,closure (farImage S j r)
theorem atInfinity_closed (S:Set (Vec n))(j:Vec n→X):IsClosed (atInfinity S j):=isClosed_iInter fun _=>isClosed_closure
theorem tails_shrink (S:Set (Vec n))(j:Vec n→X)(comp:IsCompact (closure (j '' S)))
    {O:Set X}(op:IsOpen O)(sub:atInfinity S j⊆O):∃r:ℝ,farImage S j r⊆O:=by
  let F:=fun r=>closure (farImage S j r)
  have anti:Antitone F:=fun a b ab=>closure_mono (image_mono (fun _ h=>⟨h.1,ab.trans_lt h.2⟩))
  have dis:Disjoint (closure (j '' S)∩Oᶜ) (⋂r,F r):=Set.disjoint_left.mpr fun _ h h'=>h.2 (sub h')
  obtain ⟨r,empty⟩:=(comp.inter_right op.isClosed_compl).elim_directed_family_closed F (fun _=>isClosed_closure) dis anti.directed_ge
  refine ⟨r,fun x hx=>?_⟩;by_contra no
  obtain ⟨y,hy,e⟩:=hx
  exact Set.disjoint_left.mp empty ⟨subset_closure ⟨y,hy.1,e⟩,no⟩ (subset_closure ⟨y,hy,e⟩)
theorem connected_atInfinity [NormalSpace X] (S:Set (Vec n))(one:OneEnd S)(j:Vec n→X)
    (cj:Continuous j)(comp:IsCompact (closure (j '' S))):IsPreconnected (atInfinity S j):=by
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed (atInfinity_closed S j)).mpr
  intro A B ac bc cover dis
  obtain ⟨U,V,ou,ov,au,bv,uv⟩:=normal_separation ac bc dis
  obtain ⟨r,fr⟩:=tails_shrink S j comp (ou.union ov) (cover.trans (union_subset_union au bv))
  obtain ⟨t,sides⟩:=one (j ⁻¹' U) (j ⁻¹' V) (cj.isOpen_preimage _ ou) (cj.isOpen_preimage _ ov)
    (uv.preimage j) r (fun x xs far=>fr ⟨x,⟨xs,far⟩,rfl⟩)
  have descent {P Q O T:Set X}(side:∀x∈S,t<‖x‖→j x∈O)(cut:Disjoint O T)(incl:Q⊆T)(openT:IsOpen T)(c:atInfinity S j⊆P∪Q):
      atInfinity S j⊆P:=by
    intro y hy;rcases c hy with yp|yq;exact yp
    have cl:y∈closure (farImage S j t):=mem_iInter.mp hy t
    obtain ⟨z,hz,hf⟩:=(mem_closure_iff.mp cl) T openT (incl yq)
    obtain ⟨x,⟨sx,far⟩,rfl⟩:=hf
    exact False.elim (Set.disjoint_left.mp cut (side x sx far) hz)
  exact sides.imp (fun s=>descent s uv bv ov cover) (fun s=>descent s uv.symm au ou (by simpa only [union_comm] using cover))
end EAC.ResultI.Pivot15.Ends
end
