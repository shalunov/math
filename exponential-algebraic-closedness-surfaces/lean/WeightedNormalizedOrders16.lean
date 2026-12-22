module
public import WeightedPhysicalIsolation16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16 EAC.ResultI.Count.HP
/-- One format bound on the SUM (not the maximum) over any finite collection
of actual normalized zeros. Different reduced components through the SAME
singular centre are allowed and retain their own full divisor multiplicity. -/
theorem normalized_format_bound {p n:ℕ}{R:Space p→Space n→Prop}(fmt:codedFibres R):
    ∃B:ℕ,∀(decode:Coder n)(q:ℂ→Space p)(t:ℂ)(F G:Plane→ℂ)(J:Type)[Fintype J]
      (e:J→Plane ≃ₜ Plane)(di:Injective (fun j=>e j (0,0)))
      (A:∀j,DiscAtlas (F ∘ e j) 0 0)(gh:∀j,AnalyticAt ℂ (G ∘ e j) (0,0))
      (raw:∀j,∀ᶠv in 𝓝 (t,e j (0,0)),∀s:ℂ,R (q s) (decode v) ↔ v.1=t ∧ F v.2=0 ∧ G v.2=s)
      (I:Type)[Fintype I](slot:I ↪ Σj, Fin (A j).size)(m:I→ℕ)
      (pos:∀i,0<m i)(ord:∀i,analyticOrderAt (G ∘ clockChart (A (slot i).1) (e (slot i).1) (slot i).2) 0=(m i:ℕ∞)),
      ∑i,m i≤B:=by
  obtain ⟨B,est⟩:=original_order_bound fmt
  refine ⟨B,?_⟩
  intro decode q t F G J _ e di A gh raw I _ slot m pos ord
  let cen:=fun j=>e j (0,0)
  let T:=fun i=>clockChart (A (slot i).1) (e (slot i).1) (slot i).2
  let f:=fun i=>G ∘ T i
  have ana(i):AnalyticAt ℂ (f i) 0:=by
    let j:=(slot i).1;let k:Fin (A j).size:=(slot i).2
    have c:(A j).φ k 0=(0,0):=by simp [DiscAtlas.φ,parametrization,zero_pow ((A j).epos k).ne',(A j).center]
    exact (gh j).comp_of_eq ((A j).analytic_φ k 0 (mem_ball_self (Real.exp_pos _))) c
  have centerzero(i):f i 0=0:=by
    by_contra ne;have zero:analyticOrderAt (f i) 0=0:=(ana i).analyticOrderAt_eq_zero.mpr ne
    have e':(m i:ℕ∞)=0:=(ord i).symm.trans zero
    have e'':m i=0:=by exact_mod_cast e'
    exact (pos i).ne' e''
  let split:=fun j (u:Plane)=>∀k:J,k≠j→dist u (cen j)<dist u (cen k)
  have near(i):∀ᶠu in 𝓝 (0:ℂ), split (slot i).1 (T i u) ∧ u∈rootDisc (A (slot i).1).h ((A (slot i).1).e (slot i).2) ∧
      (u≠0→deriv (f i) u≠0→isoF R (q (f i u)) (decode (t,T i u))):=by
    have ct:=clockChart_cont (A (slot i).1) (e (slot i).1) (slot i).2
    have ns:∀ᶠu in 𝓝 (0:ℂ),split (slot i).1 (T i u):=by
      apply eventually_all.mpr;intro k;by_cases eq:k=(slot i).1
      · exact .of_forall (fun _ v=>(v eq).elim)
      · have cn:cen (slot i).1≠cen k:=fun eqv=>eq (di eqv).symm
        have lt0:dist (T i 0) (cen (slot i).1)<dist (T i 0) (cen k):=by simpa only [T,clockChart_zero,←show e (slot i).1 (0,0)=cen (slot i).1 from rfl,dist_self] using dist_pos.mpr cn
        exact ((ct.dist continuousAt_const).eventually_lt (ct.dist continuousAt_const) lt0).mono (fun _ v _=>v)
    have rd:∀ᶠu in 𝓝 (0:ℂ),u∈rootDisc (A (slot i).1).h ((A (slot i).1).e (slot i).2):=isOpen_ball.mem_nhds (mem_ball_self (Real.exp_pos _))
    exact ns.and (rd.and (raw_discs decode q (e _) (A _) (slot i).2 (gh _) (raw _)))
  choose U Un mem using fun i=>_root_.mem_nhds_iff.mp (near i)
  have un(i):U i∈𝓝 (0:ℂ):=(mem i).1.mem_nhds (mem i).2
  refine est I m pos f (fun _=>0) ana ord U un (fun i z=>decode (t,T i z)) ?_ q ?_
  · intro i j z hz w hw zn wn eq
    have val:T i z=T j w:=congrArg Prod.snd (decode.injective eq)
    have so:(slot i).1=(slot j).1:=by
      by_contra n
      have v:=(Un i hz).1 _ (Ne.symm n);have h:=(Un j hw).1 _ n
      rw [val] at v;exact v.not_gt h
    have split_slot:∀(a b:Σj:J,Fin (A j).size),a.1=b.1→∀z w,z∈rootDisc (A a.1).h ((A a.1).e a.2) \ {0}→w∈rootDisc (A b.1).h ((A b.1).e b.2) \ {0}→
      clockChart (A a.1) (e a.1) a.2 z=clockChart (A b.1) (e b.1) b.2 w→a=b ∧ z=w:=by
      rintro ⟨j,k⟩ ⟨l,h⟩ rfl z w zh wh e'
      obtain ⟨rfl,zw⟩:=(A j).distinct k h z w zh wh ((e j).injective e')
      exact ⟨rfl,zw⟩
    obtain ⟨ij,zw⟩:=split_slot _ _ so z w ⟨(Un i hz).2.1,fun e=>zn (e ▸ centerzero i)⟩ ⟨(Un j hw).2.1,fun e=>wn (e ▸ centerzero j)⟩ val
    exact ⟨slot.injective ij,zw⟩
  · intro i z hz zn;exact (Un i hz).2.2 (fun e=>zn (e ▸ centerzero i))
end EAC.ResultI.Weighted15.Divisor16
end
