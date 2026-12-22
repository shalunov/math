module
public import StrictComplexCodec15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count Count.HP Count.HP.Uniform Count.HP.Geo Count.HP.Uniform.SurfaceCount StrictCone Normal14
variable {m d n:ℕ} {b:Bool} {α:Type} {U:Set (α→ℂ)}
def boxRead (c:Vec m) (δ:ℝ) (v:CR m):Vec m:=fun i=>c i+(δ:ℂ)*decode v i
def boxWrite (c:Vec m) (δ:ℝ) (z:Vec m):CR m:=encode (fun i=>(z i-c i)/(δ:ℂ))
theorem read_write (c:Vec m) {δ:ℝ} (pos:0<δ) (z:Vec m):boxRead c δ (boxWrite c δ z)=z:=by
  funext i;simp only [boxRead,boxWrite,decoded]
  have nz : (δ:ℂ)≠0 := Complex.ofReal_ne_zero.mpr pos.ne'
  field_simp [nz] <;> ring
theorem read_dist (c:Vec m) {δ:ℝ} (pos:0<δ) {v:CR m} (hv:inBox v) (i:Fin m):
    dist (boxRead c δ v i) (c i)≤2*δ:=by
  simp only [boxRead,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg pos.le]
  linarith [mul_le_mul_of_nonneg_left (norm_decode v hv i) pos.le]
theorem write_box (c z:Vec m) {δ:ℝ} (pos:0<δ) (h:∀i,dist (z i) (c i)≤δ):inBox (boxWrite c δ z):=by
  have small (j:Fin m):‖(z j-c j)/(δ:ℂ)‖≤1:=by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg pos.le,div_le_one pos]
    simpa only [dist_eq_norm] using h j
  intro j;cases j using Fin.addCases with
  | left j=>simp only [boxWrite,encode,Fin.append_left];exact (Complex.abs_re_le_norm _).trans (small j)
  | right j=>simp only [boxWrite,encode,Fin.append_right];exact (Complex.abs_im_le_norm _).trans (small j)
theorem read_form (c:Vec m) (δ:ℝ) {u:α→CR m} (hu:V b U u) (i:Fin m):
    Expr b U (fun a=>boxRead c δ (u a) i):=(Expr.const _).add ((Expr.const _).mul (code_form hu i))
theorem write_form (c:Vec m) (δ:ℝ) {z:α→Vec m} (hz:∀j,Expr b U (fun a=>z a j)):
    V b U (fun a=>boxWrite c δ (z a)):=by
  apply encode_form
  intro j
  simpa only [sub_eq_add_neg] using ((hz j).add (.const (-(c j)))).div (.const (δ:ℂ))

def bIn (c:Vec (d+n)) (δ:ℝ) (v:CR (d+n)):Vec d:=fun i=>boxRead c δ v (i.castAdd n)
def yIn (c:Vec (d+n)) (δ:ℝ) (v:CR (d+n)):Vec n:=fun i=>boxRead c δ v (Fin.natAdd d i)
def cands (P:Fin n→Polynomial (BP (d+1))) (c:Vec ((d+1)+n)) (δ:ℝ):Set (CR ((d+1)+n)):=
  {u | inBox u ∧ bIn c δ u 0≠0 ∧∀i,height (P i) (bIn c δ u,yIn c δ u i)=0}
theorem cands_format (P:Fin n→Polynomial (BP (d+1))) (c:Vec ((d+1)+n)) (δ:ℝ):
    Format false (fun _:Fin 0→ℝ=>cands P c δ):=by
  let Z:=Count.HP.joint (parameters (Fin 0)) (vars (((d+1)+n)+((d+1)+n)))
  have v:V false Z (fun z:(Fin 0→ℝ)×CR ((d+1)+n)=>z.2):=fun i=>.var (.inr ⟨_,⟨i,rfl⟩,rfl⟩)
  have br (i:Fin (d+1)):Expr false Z (fun a=>bIn c δ a.2 i):=read_form c δ v _
  have yr (i:Fin n):Expr false Z (fun a=>yIn c δ a.2 i):=read_form c δ v _
  exact (Uniform.box_form v).conj (((Form.eq (br 0) (.const 0)).neg).conj (Form.all _ (fun i=>Form.eq (height_form (P i) br (yr i)) (.const 0))))
end EAC.ResultI.Phase15
end
