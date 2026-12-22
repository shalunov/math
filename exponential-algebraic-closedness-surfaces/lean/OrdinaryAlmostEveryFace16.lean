module
public import OrdinaryWallSlices16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Toric16.General16
variable {a d e:ℕ} {W:Set (Point (a+1))}
def coordinateZero (i:Fin (a+1)):Branch a (a+1) where
  toFun v:=i.insertNth 0 v
  map_add' v w:=by funext k;induction k using i.succAboveCases <;> simp
  map_smul' c v:=by funext k;induction k using i.succAboveCases <;> simp
def baseSection (f:Cut (a+1))(i:Fin (a+1)):Branch a (a+1):=
   coordinateZero i - (f.comp (coordinateZero i)).smulRight ((f (axis i))⁻¹ • axis i)
theorem baseSection_eq (f:Cut (a+1))(i:Fin (a+1))(v:WeightCone a):baseSection f i v=wallLift f i v 0:=by
  unfold wallLift;rw [insert_split];simp [baseSection,coordinateZero,div_eq_mul_inv,smul_smul,sub_eq_add_neg]
theorem baseSection_hits (f:Cut (a+1))(i:Fin (a+1))(tr:f (axis i)≠0){x:WeightCone (a+1)}(xv:x∈f.ker):
    baseSection f i (i.removeNth x)=x:=by
  rw [baseSection_eq];apply Fin.insertNth_eq_iff.mpr;refine ⟨?_,rfl⟩
  have xx:=congrArg f (i.insertNth_self_removeNth x)
  rw [insert_split,map_add,map_smul,smul_eq_mul] at xx
  change f x=0 at xv
  rw [xv] at xx;apply (div_eq_iff tr).mpr;linarith

theorem same_kernel_of_le {f g:Cut d}(nz:f≠0)(ng:g≠0)(le:f.ker≤g.ker):f.ker=g.ker:=by
  obtain ⟨r,good⟩:=positive_transverse nz
  let k:=(f (direction r))⁻¹ • direction r
  have one:f k=1:=by simp [k,good]
  have identity (x:WeightCone d):g x=f x*g k:=by
    have hx:x-f x • k∈f.ker:=by change f (_-_)=0;simp [one]
    have y:g (x-f x • k)=0:=le hx
    simpa only [map_sub,map_smul,smul_eq_mul,sub_eq_zero] using y
  have nk:g k≠0:=fun hz=>ng (LinearMap.ext fun x=>by simp [identity x,hz])
  apply le_antisymm le;intro x hx;change g x=0 at hx
  exact (mul_eq_zero.mp ((identity x).symm.trans hx)).resolve_right nk

theorem Layout.project_onto {n:ℕ} {W:Set (Point n)}(L:Layout W d)(m:Model W e):
    Function.Surjective (realRows L.frame):=by
  obtain ⟨j,jf,_⟩:=L.covers 0 (zero_trop m.irred.1 m.closed.1);exact fun v=>⟨j v,L.onto _ jf v⟩

/-- For the actual common fan, Lebesgue-almost every point of each
rectified interface is a true single-wall point. No tacit generic chart
or conditional area-zero assumption enters the jump computation. -/
theorem Catalogue.ae_one_wall {L:Layout W d}(D:Catalogue L)(m:Model W e)
    (simple:Set.InjOn (fun f:Cut d=>f.ker) D.walls)(j:↥D.walls)(i:Fin (a+1))
    (tr:(j.val.comp (realRows L.frame)) (axis i)≠0):
    ∀ᵐv:WeightCone a,∀k:↥D.walls,k≠j→k.val (realRows L.frame (wallLift (j.val.comp (realRows L.frame)) i v 0))≠0:=by
  apply ae_all_iff.mpr;intro k;by_cases same:k=j
  · exact ae_of_all _ fun _ h=>False.elim (h same)
  let p:=realRows L.frame
  let f:=j.val.comp p
  let H:Cut a:=(k.val.comp p).comp (baseSection f i)
  have hn:H≠0:=by
    intro h
    have le:j.val.ker≤k.val.ker:=by
      intro z hz
      obtain ⟨x,eq⟩:=L.project_onto m z
      have xf:x∈f.ker:=by change j.val (p x)=0;change p x=z at eq;rw [eq];exact hz
      have no:=LinearMap.congr_fun h (i.removeNth x)
      change k.val (p (baseSection f i (i.removeNth x)))=0 at no
      rw [baseSection_hits _ _ tr xf] at no
      rwa [←eq]
    exact same (Subtype.ext (simple k.2 j.2 (same_kernel_of_le (fun z=>D.reduced (z ▸ j.2)) (fun z=>D.reduced (z ▸ k.2)) le).symm))
  have null:=Measure.addHaar_submodule volume H.ker (fun top=>hn (LinearMap.ker_eq_top.mp top))
  have yes:∀ᵐv:WeightCone a,v∉H.ker:=measure_eq_zero_iff_ae_notMem.mp null
  filter_upwards [yes] with v good _;intro bad;apply good;change k.val (p (baseSection f i v))=0
  rw [baseSection_eq];exact bad
end EAC.ResultI.StrictCone.Newton16
end
