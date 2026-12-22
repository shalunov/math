module
public import PfaffCylindrical14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open EAC.ResultI.Count.HP.Uniform Uniform.Generic14 Uniform.SurfaceCount Uniform.SurfaceSigns Uniform.Capture14
open Geo Path.RealSigns
variable {S I Z Z' : Type} {n m : ℕ}
theorem pieces_image [TopologicalSpace Z] [TopologicalSpace Z'] {V : Set Z} {K : ℕ}
    (h : PieceCover K V) {f : Z→Z'} (hc : ContinuousOn f V) : PieceCover K (f '' V) := by
  obtain ⟨D,hd,eq⟩ := h
  refine ⟨fun i=>f '' D i,fun i=>(hd i).image _ (hc.mono (eq ▸ subset_iUnion D i)),?_⟩
  rw [eq,image_iUnion]
def dilateHead (a : ℝ) (w : Space (n+1)) := Local.put (a*w 0) (Fin.tail w)
theorem dilateHead_cont (a : ℝ) : Continuous (dilateHead (n:=n) a) := by
  apply continuous_pi;intro i;cases i using Fin.cases with
  | zero => exact continuous_const.mul (continuous_apply (0 : Fin (n+1)))
  | succ i => exact continuous_apply i.succ

/-- Adjoin an arbitrary independent real variable to a witness base whose
semialgebraic cuts have uniformly bounded component number. The actual
spatial points are retained, not projected out, and all domains are unbounded. -/
theorem cylinder_closed {B : S→Set (Space n)} (old : CutPieces B) : CutPieces (cylinder B) := by
  classical
  intro I inst F hf
  obtain ⟨K,H⟩ := clipped_pieces old (dilated_form hf)
  refine ⟨K,fun s q=>cover_of_components ?_⟩
  let W := cylinder B s ∩ F q
  intro C hc
  have chooseW (z:↥C) := hc z.val z.property
  choose w hw ce using chooseW
  obtain ⟨A,hA⟩ := Finite.bddAbove_range (fun z:↥C=>|w z 0|)
  let a := max 1 A
  have pos : 0<a := zero_lt_one.trans_le (le_max_left ..)
  let d := Exact14.field q a
  let V := clipped B (dilated F) s d
  have pV : PieceCover K (dilateHead a '' V) := pieces_image (H s d) (dilateHead_cont _).continuousOn
  have sub : dilateHead a '' V ⊆ W := by
    rintro z ⟨v,⟨⟨tip,ok⟩,_⟩,rfl⟩
    exact ⟨tip,ok⟩
  apply components_bound pV sub C
  intro c h
  let i : ↥C := ⟨c,h⟩
  let v := Local.put (w i 0 /a) (Fin.tail (w i))
  have e : dilateHead a v=w i := by
    unfold dilateHead;change Local.put (a*(w i 0/a)) (Fin.tail (w i))=w i
    rw [show a*(w i 0/a)=w i 0 by field_simp];exact Fin.cons_self_tail _
  have val : v∈V := by
    refine ⟨⟨(hw i).1,?_⟩,?_⟩
    · change dilateHead a v∈F q;rw [e];exact (hw i).2
    change |w i 0/a|≤1;rw [abs_div,abs_of_pos pos,div_le_one pos]
    exact (hA (mem_range_self i)).trans (le_max_right ..)
  exact ⟨w i,⟨v,val,e⟩,ce i⟩

def cylinders (B : S→Set (Space n)) : (k:ℕ)→S→Set (Space (n+k))
  | 0 => B
  | k+1 => cylinder (cylinders B k)
theorem cylinders_closed {B : S→Set (Space n)} (old : CutPieces B) (k : ℕ) :
    CutPieces (cylinders B k) := by
  induction k with
  | zero => exact old
  | succ k ih => exact cylinder_closed ih

def trace (path : Fin n→Circuit.Code S) (x:S) : Set (Space n) := range (fun t j=>(path j).run x t)
theorem trace_cuts (path : Fin n→Circuit.Code S) : CutPieces (trace path) := by
  classical
  intro I inst F hf
  let P := S × (I→ℝ)
  let v := fun (p:P) (t:ℝ) (j:Fin n)=>(path j).run p.1 t
  have hq (i) : (circuitRing P).test (fun z:P×ℝ=>z.1.2 i) :=
    ⟨.var (some (fun x:P=>x.2 i)),fun _ _=>rfl⟩
  have hv (j) : (circuitRing P).test (fun z:P×ℝ=>v z.1 z.2 j) :=
    ⟨(path j).reparam Prod.fst,fun x t=>((path j).reparam_run Prod.fst x t).symm⟩
  obtain ⟨K,H⟩ := boundary_cells (controlled_path (circuit_control P) (q:=Prod.snd) (v:=v) hq hv hf)
  refine ⟨K,fun s q=>?_⟩
  have T := pieces_image (show PieceCover K {t|v (s,q) t∈F q} from H (s,q))
    (show ContinuousOn (v (s,q)) _ from (continuous_pi (fun j=> continuousOn_univ.mp ((path j).analytic s).continuousOn)).continuousOn)
  convert! T using 1
  ext z;constructor
  · rintro ⟨⟨t,rfl⟩,ht⟩;exact ⟨t,ht,rfl⟩
  rintro ⟨t,h,rfl⟩;exact ⟨⟨t,rfl⟩,h⟩

/-- Full uniform spatial component control: any number of unrestricted
independent auxiliary real coordinates, one shared nonlinear coordinate
with arbitrary fixed circuit depth, and *any* simultaneous semialgebraic
relation, in any ambient dimension. This goes beyond one-output boundaries. -/
theorem circuit_spatial (path : Fin n→Circuit.Code S) (k : ℕ) :
    CutPieces (cylinders (trace path) k) := cylinders_closed (trace_cuts path) k
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
