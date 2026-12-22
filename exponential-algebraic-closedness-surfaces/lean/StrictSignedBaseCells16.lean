module
public import StrictGraphFluxBank16
public import OrdinaryCatalogueBalance16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical
variable {d:ℕ} {H:Finset (Cut d)}
abbrev Chamber (H:Finset (Cut d)):={σ:Code H//(patch H σ).Nonempty}
def signed (σ:Code H)(a:↥H):WeightCone d→L[ℝ]ℝ:=if σ a then -a.val.toContinuousLinearMap else a.val.toContinuousLinearMap

theorem patch_signed (σ:Code H):
    patch H σ=strictChamber ⊤ (signed σ):=by
  ext x;constructor
  · rintro ⟨reg,rfl⟩;refine ⟨Submodule.mem_top,fun a=>?_⟩
    rcases lt_or_gt_of_ne (reg _ a.property) with l|g
    · simpa [signed,label,l.not_gt] using l
    simpa [signed,label,g] using g
  rintro ⟨_,all⟩
  have sig (a:↥H):a.val x≠0 ∧ label H x a=σ a:=by
    have h:=all a
    cases e:σ a with
    | false=>have l:a.val x<0:=by simpa [signed,e] using h
             exact ⟨l.ne,by simp [label,l.not_gt]⟩
    | true=>have l:0<a.val x:=by simpa [signed,e] using h
            exact ⟨l.ne',by simp [label,l]⟩
  exact ⟨fun f hf=>(sig ⟨f,hf⟩).1,funext fun a=>(sig a).2⟩

structure ChamberRep (i:Chamber H) where
  C:Cell (WeightCone d)
  e:Fin C.m ↪ ↥H
  full:C.S=⊤
  normal:∀k,C.a k=signed i.val (e k)
  offset:∀k,C.b k= -C.a k C.o
  shape:C.carrier=closure (patch H i.val)
  center:C.o∈patch H i.val

theorem represented (i:Chamber H):Nonempty (ChamberRep i):=by
  obtain ⟨x,hx⟩:=i.2
  obtain ⟨C,e,co,full,forms,off,car⟩:=chamber_cell ⊤ (signed i.val) x ((patch_signed i.val) ▸ hx)
  refine ⟨⟨C,e,full,fun k=>congrFun forms k,fun k=>?_,car.trans (congrArg closure (patch_signed i.val).symm),co ▸ hx⟩⟩
  rw [off k,co,forms,Function.comp_apply]

def chamberRep (i:Chamber H):ChamberRep i:=(represented i).some
variable {i:Chamber H} (B:ChamberRep i)
theorem ChamberRep.weak:B.C.carrier=weakChamber ⊤ (signed i.val):=by
  rw [B.shape,patch_signed,chamber_closure _ _];exact patch_signed i.val ▸ B.center
theorem ChamberRep.active_iff (y:WeightCone d)(k:Fin B.C.m):B.C.active y k ↔ B.C.a k y=0:=by
  change B.C.a k (y-B.C.o)=B.C.b k ↔ _;rw [B.offset,map_sub];constructor <;> intro h <;> linarith
theorem ChamberRep.tangent_eq (k:Fin B.C.m):B.C.tangent k=((B.C.a k).ker:Set (WeightCone d)):=by
  ext v;change (v∈B.C.S ∧ B.C.a k v=0) ↔ B.C.a k v=0;rw [B.full];simp
theorem signed_zero (σ:Code H)(a:↥H)(y:WeightCone d):signed σ a y=0 ↔ a.val y=0:=by
  cases e:σ a <;> simp [signed,e]
theorem signed_ne (red:0∉H)(σ:Code H)(a:↥H):signed σ a≠0:=by
  intro h;apply red
  have az:a.val=0:=by apply LinearMap.ext;intro v;exact (signed_zero σ a v).mp (DFunLike.congr_fun h v)
  exact az ▸ a.property
theorem ChamberRep.wall_norm {x:WeightCone d}{k:Fin B.C.m}(h:B.C.Wall x k)(a:↥H)(az:a.val x=0)(red:0∉H):
    (B.C.a k).ker=(signed i.val a).ker:=by
  apply Cell.ker_eq_of_le (B.C.nz_facet k) (signed_ne red i.val a)
  intro v hv
  exact B.C.wall_annihilates h (signed i.val a) (fun y ym=>(show y∈weakChamber ⊤ (signed i.val) from B.weak ▸ ym).2 a)
    ((signed_zero ..).mpr az) v ((B.tangent_eq k).symm ▸ hv)
end EAC.ResultI.StrictCone.Newton16
end
