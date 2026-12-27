import IU1077EdgeContraction
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Incidence

def descend (H : Subgroup E) : (E ⧸ H.map up) → Q ⧸ H.map ρ :=
  sendCoset ρ (fun g ⟨x,hx,hg⟩ => ⟨_,hx,congrArg ρ (show x = g from hg)⟩)
def project (x : Node up) : Node ρ := ⟨x.1,descend x.1.K x.2⟩
def projectEdge (d : Dart up) : Dart ρ := ⟨d.1,descend d.1.1.K d.2⟩
def projectCell (p : Triangle E) : Triangle Q := (ρ p.1,p.2)

@[simp] theorem project_node (v : V) (g : E) : project (node up v g) = node ρ v (ρ g) := rfl
@[simp] theorem project_dart (e : Edge) (s : Bool) (g : E) :
    projectEdge (dart up e s g) = dart ρ e s (ρ g) := rfl

theorem project_source (d : Dart up) : project (source up d) = source ρ (projectEdge d) := by
  obtain ⟨e,s,g,rfl⟩ := every_dart up d
  rfl
theorem project_target (d : Dart up) : project (target up d) = target ρ (projectEdge d) := by
  obtain ⟨e,s,g,rfl⟩ := every_dart up d
  rfl

theorem face_maps (t : Triangle E) :
    projectEdge (baseSide up t) = baseSide ρ (projectCell t) ∧
    projectEdge (leftSide up t) = leftSide ρ (projectCell t) ∧
    projectEdge (rightSide up t) = rightSide ρ (projectCell t) := ⟨rfl,rfl,rfl⟩

theorem equivariant (g : E) (x : Node up) (d : Dart up) :
    project (translate up g x) = translate ρ (ρ g) (project x) ∧
    projectEdge (translateEdge up g d) = translateEdge ρ (ρ g) (projectEdge d) := by
  obtain ⟨v,h,rfl⟩ := every_node up x
  obtain ⟨e,s,k,rfl⟩ := every_dart up d
  rw [translate_node,translate_dart,project_node,project_node,project_dart,project_dart,
    map_mul,map_mul,translate_node,translate_dart]
  exact ⟨rfl,rfl⟩

theorem stabilizer {g : E} (hg : g ∈ Seed) (x : Node up) (h : translate up g x = x) : g = 1 := by
  obtain ⟨v,u,rfl⟩ := every_node up x
  rw [translate_node,node_eq,up,Subgroup.map_id] at h
  have hi := v.K.inv_mem h
  rw [mul_inv_rev,inv_inv,← mul_assoc] at hi
  exact no_local_kernel hg u⁻¹ v.loc (by rwa [inv_inv])

/-- Any specified chamber at an image vertex has a unique representative
at the given lift of the vertex. -/
theorem lift_frame {x : Node up} {v : V} {q : Q} (h : project x = node ρ v q) :
    ∃! g : E, node up v g = x ∧ ρ g = q := by
  obtain ⟨u,a,rfl⟩ := every_node up x
  have e : u = v := congrArg Sigma.fst h
  subst v
  obtain ⟨k,hk⟩ := frames ρ h
  refine ⟨a*k.val,⟨rechart up u a k,(map_mul _ _ _).trans hk⟩,?_⟩
  intro g hg
  obtain ⟨j,hj⟩ := frames up hg.1.symm
  change a*j.val = g at hj
  have he : ρ j = ρ k := mul_left_cancel
    ((map_mul ρ a j.val).symm.trans ((congrArg ρ hj).trans (hg.2.trans hk.symm)))
  rw [← hj,local_injective j.property k.property he]

theorem covering {x : Node up} {d : Dart ρ} (h : project x = source ρ d) :
    ∃! e : Dart up, source up e = x ∧ projectEdge e = d := by
  obtain ⟨e,s,q,rfl⟩ := every_dart ρ d
  obtain ⟨a,⟨ha,hq⟩,hu⟩ := lift_frame (show project x = node ρ (start e s) q from h)
  refine ⟨dart up e s a,⟨ha,by rw [project_dart,hq]⟩,?_⟩
  intro t ht
  obtain ⟨b,j,w,rfl⟩ := every_dart up t
  have he : (b,j) = (e,s) := congrArg Sigma.fst ht.2
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have hm := (dart_eq ρ).mp (show dart ρ b j (ρ w) = dart ρ b j q from ht.2)
  obtain ⟨u,hu',hv⟩ := hm
  have hw : w*u = a := hu _ ⟨(rechart up (start b j) w ⟨u,start_le b j hu'⟩).trans ht.1,
    by rw [map_mul,hv,mul_inv_cancel_left]⟩
  rw [← hw]
  exact (reedge up b j w ⟨u,hu'⟩).symm

end Incidence

end
end IU1077.Cap.Development
