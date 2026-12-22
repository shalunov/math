module
public import StrictOrderComparison16
@[expose] public section
noncomputable section
open Set Filter Topology Matrix
open scoped Classical
namespace EAC.ResultI.Toric16.Kummer
open Normal14 StrictCone Newton
variable {d n:ℕ} {W:Set (Point n)}

theorem powerOrders_det (D:Data d) (mp:0<D.2.2.2):(castOrders (powerOrders D)).det≠0:=by
  intro dz
  obtain ⟨x,nx,eq⟩:=(castOrders (powerOrders D)).exists_mulVec_eq_zero_iff.mpr dz
  let c (i:Fin d):ℕ:=D.2.1*D.1 i
  let s:ℂ:=∑j,x j
  have ent (i j:Fin d):castOrders (powerOrders D) i j=
      (D.2.2.2:ℂ)*((if i=j then 1 else 0)+(c i:ℂ)):=by
    unfold castOrders;rw [powerOrders_entry];push_cast [c];split <;> simp_all
  have ne:(D.2.2.2:ℂ)≠0:=by exact_mod_cast mp.ne'
  have v (i:Fin d):x i+(c i:ℂ)*s=0:=by
    have h:=congrFun eq i
    change ∑j,castOrders (powerOrders D) i j*x j=0 at h
    simp_rw [ent,mul_assoc,add_mul,ite_mul,one_mul,zero_mul] at h
    rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_ite_eq,←Finset.mul_sum] at h
    exact (mul_eq_zero.mp (by simpa using h : (D.2.2.2:ℂ)*(x i+(c i:ℂ)*s)=0)).resolve_left ne
  have he:(∑i,(x i+(c i:ℂ)*s))=0:=by simp [v]
  rw [Finset.sum_add_distrib,←Finset.sum_mul] at he
  have hs:s*(1+((∑i,c i:ℕ):ℂ))=0:=by push_cast;change s+(∑i,(c i:ℂ))*s=0 at he;linear_combination he
  have hp:(1+((∑i,c i:ℕ):ℂ))≠0:=by exact_mod_cast (show 1+∑i,c i≠0 by omega)
  have zs: s=0:=(mul_eq_zero.mp hs).resolve_right hp
  apply nx;funext i;simpa [zs] using v i

theorem sector_orders (D:Data d) (rp:0<D.2.2.1) (B:Rows d n) (A:Rows n d)
    (u:Fin n→Vec d→ℂ) (au:∀i,AnalyticAt ℂ (u i) 0) (nu:∀i,u i 0≠0)
    (near:∀ᶠ t in 𝓝 (0:Vec d),Torus t→∃p∈W,(∀i,p.2 i=u i t*chi (A i) t) ∧ monMap B p.2=input D t):
    B*A=powerOrders D:=by
  let v (i:Fin d) (t:Vec d):=monMap B (fun j=>u j t) i
  apply orders_unique _ _ (input D) v (fun i _=>baseUnit D i)
  · intro i;change AnalyticAt ℂ (fun t=>∏j,(u j t)^(B i j)) 0
    exact Finset.analyticAt_fun_prod _ fun j _=>(au j).fun_zpow (nu j)
  · exact mon_torus B nu
  · filter_upwards [near] with t h ht i
    obtain ⟨p,_,eq,im⟩:=h ht
    rw [←im,mon_comp B A ht]
    change chi (B i) p.2=chi (B i) (fun j=>u j t)*chi (B i) (monMap A t)
    simp only [chi,eq,mul_zpow,Finset.prod_mul_distrib];rfl
  · intro i;exact analyticAt_const
  · exact baseUnit_ne _ rp
  · exact Eventually.of_forall fun t _ i=>input_orders D t i

/-- Nonzero actual limiting projected logarithmic volume for every full-dimensional
dominant integral projection, with original-variety points on the SAME chart. -/
theorem dominant_order_chart {V:Set (Point n)} {R:Point n→Prop} (fib:FiberModel V R W)
    (dim:¬AtLeast W Prod.snd (d+1)) (B:Rows d n) (dom:Dominant W (fun p=>monMap B p.2)):
    ∃A:Rows n d,∃u:Fin n→Vec d→ℂ,(∀i,AnalyticAt ℂ (u i) 0) ∧ (∀i,u i 0≠0) ∧
      (∀ᶠ t in 𝓝 (0:Vec d),Torus t→∃p∈W,∀i,p.2 i=u i t*chi (A i) t) ∧
      (castOrders B*castOrders A).det≠0:=by
  obtain ⟨D,rp,mp,A,u,an,nz,h⟩:=actual_sector fib dim B dom
  refine ⟨A,u,an,nz,h.mono (fun t h ht=>?_ ),?_⟩
  · obtain ⟨p,hp,pair,_⟩:=h ht;exact ⟨p,hp,pair⟩
  have eq:=sector_orders D rp B A u an nz h
  have casts:castOrders B*castOrders A=castOrders (B*A):=by ext i j;simp [castOrders,Matrix.mul_apply]
  rw [casts,eq];exact powerOrders_det D mp

end EAC.ResultI.Toric16.Kummer
end
