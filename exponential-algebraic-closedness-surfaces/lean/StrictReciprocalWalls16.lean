module
public import StrictSignedBaseCells16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical
variable {d:ℕ} {H:Finset (Cut d)} {i:Chamber H}
variable (B:ChamberRep i) {x:WeightCone d} {k:Fin B.C.m}
def SameSigns (H:Finset (Cut d))(x y:WeightCone d):Prop:=
  ∀a:↥H,(a.val x=0 ↔ a.val y=0) ∧ (0<a.val x ↔ 0<a.val y)
theorem SameSigns.sides {x y:WeightCone d}(sg:SameSigns H x y)(u:WeightCone d):
    side H x u=side H y u:=by
  ext a;simp only [side,(sg a).1,(sg a).2]
theorem ChamberRep.signs_near (wall:B.C.Wall x k)(red:0∉H):
    ∀ᶠo in 𝓝 (⟨x,(B.active_iff x k).mp wall.2.1⟩:(B.C.a k).ker),SameSigns H o.val x:=by
  apply eventually_all.mpr;intro a
  by_cases eq:a.val x=0
  · have norm:=B.wall_norm wall a eq red
    apply Eventually.of_forall;intro o
    have hb:o.val∈(signed i.val a).ker:=norm ▸ o.property
    have dead: a.val o.val=0:=(signed_zero ..).mp hb
    simp [dead,eq]
  have con:Continuous (fun o:(B.C.a k).ker=>a.val o.val):=a.val.continuous_of_finiteDimensional.comp continuous_subtype_val
  rcases lt_or_gt_of_ne eq with lt|gt
  · filter_upwards [(isOpen_lt con continuous_const).mem_nhds lt] with o (neg:a.val o.val<0)
    simp [lt.ne,lt.not_gt,neg.ne,neg.not_gt]
  filter_upwards [(isOpen_lt continuous_const con).mem_nhds gt] with o (pos:0<a.val o.val)
  simp [gt.ne',gt,pos,pos.ne']

theorem ChamberRep.simple_trans (wall:B.C.Wall x k)(red:0∉H) {u:WeightCone d}
    (tr:B.C.a k u≠0):SimpleAlong H x u:=by
  intro a am az dead;apply tr
  have ker:=B.wall_norm wall ⟨a,am⟩ az red
  exact (show u∈(B.C.a k).ker from ker.symm ▸ (show u∈(signed i.val ⟨a,am⟩).ker from (signed_zero ..).mpr dead))

theorem ChamberRep.regular_mem {y:WeightCone d}(mem:y∈B.C.carrier)(reg:regular H y):y∈patch H i.val:=by
  rw [B.weak] at mem;rw [patch_signed];refine ⟨Submodule.mem_top,fun a=>?_⟩
  exact lt_of_le_of_ne (mem.2 a) (fun zero=>reg _ a.property ((signed_zero ..).mp zero))

theorem ChamberRep.inward_code (wall:B.C.Wall x k)(red:0∉H) {u:WeightCone d}(neg:B.C.a k u<0):
    side H x u=i.val:=by
  have ray:=B.C.ray wall.1 (show u∈B.C.S by rw [B.full];exact Submodule.mem_top) (fun j act=>by rw [wall.2.2 j act];exact neg.le)
  obtain ⟨t,ct,pat⟩:=(ray.and (side_eventual H x u (B.simple_trans wall red neg.ne))).exists
  exact pat.2.symm.trans (B.regular_mem ct pat.1).2

theorem ChamberRep.across (wall:B.C.Wall x k)(red:0∉H) {u:WeightCone d}(neg:B.C.a k u<0):
    ∃i':Chamber H, i'.val=side H x (-u) ∧ ∃l:Fin (chamberRep i').C.m,
      (chamberRep i').C.Wall x l ∧ B.C.tangent k=(chamberRep i').C.tangent l ∧
      (chamberRep i').C.a l (-u)<0:=by
  have tr:B.C.a k (-u)≠0:=by rw [map_neg,neg_ne_zero];exact neg.ne
  have ev:=side_eventual H x (-u) (B.simple_trans wall red tr)
  obtain ⟨_,some⟩:=ev.exists
  let i':Chamber H:=⟨side H x (-u),_,some⟩
  let D:=chamberRep i'
  have lim:Tendsto (slide x (-u)) (𝓝[>] 0) (𝓝 x):=by
    have cont:Continuous (slide x (-u)):=continuous_const.add (continuous_id.smul continuous_const)
    simpa [slide] using (cont.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have inside:x∈D.C.carrier:=D.shape.symm ▸ mem_closure_of_tendsto lim ev
  have direction (l:Fin D.C.m)(act:D.C.active x l):D.C.a l (-u)<0:=by
    obtain ⟨t,pt,tp⟩:=(ev.and self_mem_nhdsWithin).exists
    have st:=((patch_signed i'.val) ▸ (show slide x (-u) t∈patch H i'.val from pt)).2 (D.e l)
    rw [←D.normal,slide,map_add,map_smul,smul_eq_mul,(D.active_iff x l).mp act,zero_add] at st
    exact neg_of_mul_neg_right st (show 0≤t from le_of_lt tp)
  have tan (l:Fin D.C.m)(act:D.C.active x l):B.C.tangent k=D.C.tangent l:=by
    have act':= (D.active_iff x l).mp act
    rw [D.normal l] at act'
    have eq:=B.wall_norm wall (D.e l) ((signed_zero ..).mp act') red
    rw [B.tangent_eq,D.tangent_eq,D.normal l,eq]
    ext v;exact (signed_zero i.val (D.e l) v).trans (signed_zero i'.val (D.e l) v).symm
  have exist':∃l,D.C.active x l:=by
    by_contra! no
    have ray:=D.C.ray inside (show u∈D.C.S by rw [D.full];exact Submodule.mem_top) (fun l al=>(no l al).elim)
    have v:=side_eventual H x u (B.simple_trans wall red neg.ne)
    obtain ⟨t,ct,pat⟩:=(ray.and v).exists
    have eq:i'.val=i.val:= (D.regular_mem ct pat.1).2.symm.trans (pat.2.trans (B.inward_code wall red neg))
    obtain ⟨t,pt,tp⟩:=(ev.and self_mem_nhdsWithin).exists
    have bad:slide x (-u) t∈patch H i.val:=eq ▸ (show slide x (-u) t∈patch H i'.val from pt)
    have ne:=((patch_signed i.val) ▸ bad).2 (B.e k)
    rw [←B.normal,slide,map_add,map_smul,smul_eq_mul,(B.active_iff x k).mp wall.2.1,zero_add,map_neg] at ne
    exact (mul_pos (show 0<t from tp) (neg_pos.mpr neg)).not_gt ne
  obtain ⟨l,act⟩:=exist'
  exact ⟨i',rfl,l,D.C.unique_active inside act (fun j aj=>(tan j aj).symm.trans (tan l act)),tan l act,direction l act⟩
end EAC.ResultI.StrictCone.Newton16
end
