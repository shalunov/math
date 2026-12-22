module
public import StrictProjectiveModel16
public import ProjectiveEndsMixed16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Weighted15.BiProjective16
open Pivot15.Ends
variable {n m:ℕ}
abbrev World (n m:ℕ):=Mat (n+1)×Mat (m+1)
def Eslow (n m:ℕ):Set (World n m):={p|p.2 0 0=0}
def Efast (n m:ℕ):Set (World n m):={p|p.1 0 0=0}
theorem slow_closed (n m:ℕ):IsClosed (Eslow n m):=isClosed_eq (show Continuous (fun p:World n m=>p.2 0 0) by fun_prop) continuous_const
def readBlock (a:Fin (n+1))(p:Mat (n+1)):Vec n:=fun i=>normal a p i.succ
theorem readBlock_cont {p:Mat (n+1)}{a:Fin (n+1)}(nz:p a a≠0):ContinuousAt (readBlock a) p:=by
  apply continuousAt_pi.mpr;intro i;exact (continuous_apply i.succ).continuousAt.comp (normal_cont a nz)
theorem readBlock_affine (x:Vec n):readBlock 0 (proj (hom x))=x:=by
  funext i;unfold readBlock;rw [read_normal _ _ (one_ne_zero:hom x 0≠0)];change x i/1=x i;exact div_one _
theorem at_inf_fast (S:Set (Vec n))(B:Rows m n) {p:World n m}(hp:p∈atInfinity S (graphPoint B)):
    p∈Efast n m:=by
  change p.1 0 0=0;by_contra nz
  let r:=‖readBlock 0 p.1‖+1
  have cont:ContinuousAt (fun v:World n m=>‖readBlock 0 v.1‖) p:=(readBlock_cont nz).norm.comp continuous_fst.continuousAt
  have good:∀ᶠ v:World n m in 𝓝 p,‖readBlock 0 v.1‖ < r:=cont.eventually_lt_const (lt_add_one _)
  have live:p∈closure (graphPoint B '' {x∈S|r<‖x‖}):=mem_iInter.mp hp r
  obtain ⟨t,ht,h'⟩:=((mem_closure_iff_frequently.mp live).and_eventually good).exists
  obtain ⟨x,hx,rfl⟩:=ht
  exact (not_lt_of_ge hx.2.le) (by simpa only [graphPoint,readBlock_affine] using h')
theorem infinity_compact_member (S:Set (Vec n))(B:Rows m n) {p:World n m}(h:p∈atInfinity S (graphPoint B)):
    p∈graphClosure S B:=closure_mono (image_mono (show {x∈S|0<‖x‖}⊆S from fun _ h=>h.1)) (mem_iInter.mp h 0)
theorem actual_matrices (S:Set (Vec n))(B:Rows m n){p:World n m}(h:p∈graphClosure S B):
    p.1∈projective (n+1) ∧ p.2∈projective (m+1):=by
  apply (closure_minimal (s:=graphPoint B '' S) (t:=projective (n+1)×ˢprojective (m+1)) ?_ ((compact_projective _).prod (compact_projective _)).isClosed) h
  rintro _ ⟨x,_,rfl⟩;exact ⟨proj_mem (hom_ne _),proj_mem (hom_ne _)⟩

abbrev J (n m:ℕ):=Fin ((n+1)+(m+1))
def fastSlot (i:Fin (n+1)):J n m:=finSumFinEquiv (.inl i)
def slowSlot (i:Fin (m+1)):J n m:=finSumFinEquiv (.inr i)
def pack (x:Vec (n+1))(y:Vec (m+1)):Vec ((n+1)+(m+1)):=Sum.elim x y ∘ finSumFinEquiv.symm
theorem pack_fast (x:Vec (n+1))(y:Vec (m+1))(i):pack x y (fastSlot i)=x i:=by simp only [pack,fastSlot,Function.comp_apply,Equiv.symm_apply_apply];rfl
theorem pack_slow (x:Vec (n+1))(y:Vec (m+1))(i):pack x y (slowSlot i)=y i:=by simp only [pack,slowSlot,Function.comp_apply,Equiv.symm_apply_apply];rfl
def chart (a:Fin (n+1))(b:Fin (m+1))(p:World n m):Vec ((n+1)+(m+1)):=pack (normal a p.1) (normal b p.2)
def active (a:Fin (n+1))(b:Fin (m+1)):Set (World n m):={p|p.1 a a≠0 ∧ p.2 b b≠0}
theorem active_open (a:Fin (n+1))(b:Fin (m+1)):IsOpen (active a b):=(isOpen_ne_fun (by fun_prop : Continuous (fun v:World n m=>v.1 a a)) continuous_const).inter (isOpen_ne_fun (by fun_prop : Continuous (fun v:World n m=>v.2 b b)) continuous_const)
theorem chart_cont {a:Fin (n+1)}{b:Fin (m+1)}{p:World n m}(hp:p∈active a b):ContinuousAt (chart a b) p:=by
  apply continuousAt_pi.mpr;intro j;obtain ⟨j,rfl⟩:=finSumFinEquiv.surjective j
  cases j with
  | inl i=>simp only [chart,pack,Function.comp_apply,Equiv.symm_apply_apply];exact (continuous_apply i).continuousAt.comp ((normal_cont _ hp.1).comp continuous_fst.continuousAt)
  | inr i=>simp only [chart,pack,Function.comp_apply,Equiv.symm_apply_apply];exact (continuous_apply i).continuousAt.comp ((normal_cont _ hp.2).comp continuous_snd.continuousAt)
theorem time_zero (a:Fin (n+1))(b:Fin (m+1)){p:World n m}(atp:p∈active a b)(hp:p.1∈projective (n+1))(hq:p.2∈projective (m+1)):
    (chart a b p (fastSlot 0)=0 ↔ p∈Efast n m) ∧ (chart a b p (slowSlot 0)=0 ↔ p∈Eslow n m):=by
  have pivot {v:ℕ}{M:Mat (v+1)}{a:Fin (v+1)}(hm:M∈projective (v+1))(ha:M a a≠0):normal a M 0=0 ↔M 0 0=0:=by
    have e:=not_congr (pivot_iff (z:=normal a M) (a:=0));rw [reconstruct hm ha] at e;simpa using e.symm
  unfold chart;rw [pack_fast,pack_slow];exact ⟨pivot hp atp.1,pivot hq atp.2⟩
end EAC.ResultI.Weighted15.BiProjective16
end
