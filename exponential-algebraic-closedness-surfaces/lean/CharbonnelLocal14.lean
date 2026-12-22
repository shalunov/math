module
public import CharbonnelDensity14
public import CharbonnelSigma14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
open EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.Generic14
variable {S:Type} {n:ℕ}
theorem quiet_of_local {X:Type} [PseudoMetricSpace X] {A:Set X}
    (test:∀c r,interior (A∩ball c r)=∅→interior (closure (A∩ball c r))=∅) : Quiet A := by
  intro U uo inc x hx
  by_contra no
  have op:IsOpen (U∩(closure (interior A))ᶜ):=uo.inter isClosed_closure.isOpen_compl
  obtain ⟨r,rp,sub⟩:=Metric.isOpen_iff.mp op x ⟨hx,no⟩
  let D:=ball x r
  have thin:interior (A∩D)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr;intro y hy
    have inD:y∈D:=(interior_subset hy).2
    exact (sub inD).2 (subset_closure (interior_mono inter_subset_left hy))
  have dense:D⊆closure (A∩D):=by
    intro y hy;apply _root_.mem_closure_iff.mpr;intro O ho hO
    obtain ⟨z,⟨hz,hd⟩,ha⟩:=_root_.mem_closure_iff.mp (inc (sub hy).1) (O∩D) (ho.inter isOpen_ball) ⟨hO,hy⟩
    exact ⟨z,hz,ha,hd⟩
  have bad:=interior_maximal dense isOpen_ball (mem_ball_self rp);rw [test x r thin] at bad;exact bad

theorem Description.ball {B:S→Set (Space n)} (h:Description S B) (c:Space n) (r:ℝ) :
    Description S (fun s=>B s ∩ Metric.ball c r) := by
  let R:=fun (_:Fin 0→ℝ) (x y:Space n)=>x=y ∧ ‖x-c‖<r
  have rrel:Semirel R:=by
    intro α U q x y hq hx hy
    have eq: Form false U (fun a=>x a=y a):=(Form.all _ (fun i=>Uniform.eq (hx i) (hy i))).congr (fun _=>funext_iff.symm)
    exact eq.conj (norm_lt_form (fun i=>Uniform.sub (hx i) (Uniform.c (c i))) (Uniform.c r))
  have H:=Description.rel rrel h (fun _=>0)
  convert! H using 1;funext s;ext y
  change (y∈B s ∧ dist y c<r) ↔ ∃x∈B s,x=y ∧ ‖x-c‖<r
  simp [dist_eq_norm]

def unpackH (n:ℕ): Space (n+1) ≃ₜ Space n×ℝ where
  toFun w:=(Fin.tail w,w 0)
  invFun p:=Fin.cons p.2 p.1
  left_inv w:=Fin.cons_self_tail w
  right_inv p:=by rcases p with ⟨x,t⟩;simp
  continuous_toFun:= (continuous_pi (fun i=>continuous_apply i.succ)).prodMk (continuous_apply 0)
  continuous_invFun:=by
    apply continuous_pi;intro i;cases i using Fin.cases with
    | zero=>exact continuous_snd
    | succ i=>exact (continuous_apply i).comp continuous_fst

def bandView (B:S→Set (Space (n+1))) (l r:ℝ) (s:S) :=
  {x:Space n|∃t∈Ioo l r,Fin.cons t x∈B s}
theorem Description.bandView {B:S→Set (Space (n+1))} (h:Description S B) (l r:ℝ) :
    Description S (Charbonnel.bandView B l r) := by
  let R:=fun (_:Fin 0→ℝ) (w:Space (n+1)) (y:Space n)=>w 0∈Ioo l r ∧ Fin.tail w=y
  have rrel:Semirel R:=by
    intro α U q x y hq hx hy
    refine ((Uniform.lt (Uniform.c _) (hx 0)).conj (Uniform.lt (hx 0) (Uniform.c _))).conj ?_
    apply (Form.all _ (fun i=>Uniform.eq (hx i.succ) (hy i))).congr
    intro a;exact funext_iff.symm
  have H:=Description.rel rrel h (fun _=>0)
  convert! H using 1;funext s;ext y;constructor
  · rintro ⟨t,ht,hb⟩;exact ⟨Fin.cons t y,hb,ht,Fin.tail_cons ..⟩
  rintro ⟨w,hw,h0,he⟩;refine ⟨w 0,h0,?_⟩;rw [←he,Fin.cons_self_tail];exact hw

theorem fibre_caps {B:S→Set (Space (n+1))} (h:Description S B) (s:S) (x:Space n) :
    ∃K,PieceCover K {t:ℝ|Fin.cons t x∈B s} := by
  let F:=fun p:Fin n→ℝ=>{w:Space (n+1)|Fin.tail w=p}
  have hf:Format false F:=by
    apply format_of;intro α U q w hq hw
    apply (Form.all _ (fun i=>Uniform.eq (hw i.succ) (hq i))).congr;intro a;exact funext_iff.symm
  obtain ⟨K,H⟩:=h.cuts hf;refine ⟨K,?_⟩
  convert! pieces_image (H s x) (continuous_apply (0:Fin (n+1))).continuousOn using 1
  ext t;constructor
  · intro ht;exact ⟨Fin.cons t x,⟨ht,Fin.tail_cons ..⟩,Fin.cons_zero ..⟩
  rintro ⟨w,⟨hw,he⟩,rfl⟩;change Fin.tail w=x at he;change Fin.cons (w 0) x∈B s;rw [←he,Fin.cons_self_tail];exact hw
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
end
