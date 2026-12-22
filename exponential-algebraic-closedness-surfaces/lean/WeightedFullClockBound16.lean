module
public import WeightedIntrinsicOrder16
public import WeightedOriginalBranchOrders16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open EAC EACJensen16 EACJensen16.Raw16 EAC.ResultI.Phase15 EAC.ResultI.StrictCone EAC.ResultI.Count.HP EAC.ResultI.StrictCone.Freeze15
variable {n b p:ℕ}{V:Set (Point n)}
def FullClockBound (B:ℕ)(f:Vec 3→Vec n)(H:Fin b→Fin n→ℤ)(c a:Fin b→Fin p)
    (F G:MvPolynomial (Vars p 3 n b) ℂ)(O:Set (Vec 3)):Prop:=
  ∀(t:ℂ)(q:Vec p)(J:Type)[Fintype J](x:J→Plane),Injective x→
    (∀j,O∈𝓝 (vecClock (t,x j)))→(∀j,∀ᶠz in 𝓝 (vecClock (t,x j)),cap 1 H c q f z)→
    (∀j,AnalyticAt ℂ f (vecClock (t,x j)))→
    (∀j,fiberValue f H c a q t F (x j)=0)→(∀j,¬fiberValue f H c a q t F=ᶠ[𝓝 (x j)] 0)→
    ∑j,fullMass (fiberValue f H c a q t F) (fiberValue f H c a q t G) (x j)≤B
theorem chart_full_orders (A:Set (Vec 3×Vec n))(ac:ComplexCode A)(f:Vec 3→Vec n)(O:Set (Vec 3))
    (hit:∀z∈O,∀v,(z,v)∈A ↔ v=f z)(H:Fin b→Fin n→ℤ)(c a:Fin b→Fin p)
    (F G:MvPolynomial (Vars p 3 n b) ℂ):∃B,FullClockBound B f H c a F G O:=by
  let a':=Fin.succ∘(Fin.succ∘a);let c':=Fin.succ∘(Fin.succ∘c)
  let P:=cutBundle (fixOld F) (MvPolynomial.rename upVar G)
  let R:=Raw16.raw A 1 H c' a' P
  obtain ⟨B,ord⟩:=normalized_format_bound (raw_coded A ac 1 H c' a' P)
  refine ⟨B,?_⟩
  intro t q J _ x di inter bd hol roots non
  let f0:=fiberValue f H c a q t F;let g0:=fiberValue f H c a q t G
  have fa(j):AnalyticAt ℂ f0 (x j):=fiberValue_analytic f H c a q t F _ (hol j)
  have ga(j):AnalyticAt ℂ g0 (x j):=fiberValue_analytic f H c a q t G _ (hol j)
  let W(j:J):FullPointNormalization f0 (x j):=(full_point_normalization (fa j) (roots j) (non j)).some
  let e:=fun j=>framedHomeo (x j) (W j).dir (W j).nonzero
  let atlas':=fun j=>(W j).atlas
  have h0(j):e j (0,0)=x j:=by simp [e,framedHomeo,lineFrame]
  let pa:=fun s:ℂ=>encode (Fin.cons s (Fin.cons t q))
  have rawj(j):∀ᶠz in 𝓝 (t,e j (0,0)),∀s:ℂ,R (pa s) (clockCoder z) ↔ z.1=t ∧ f0 z.2=0 ∧ g0 z.2=s:=by
    rw [h0]
    filter_upwards [(vecClock.continuous.continuousAt (x:=(t,x j))).tendsto.eventually (inter_mem (inter j) (bd j))] with z hz s
    have cap':∀i,-Real.pi<(Raw16.shift H c' (Fin.cons s (Fin.cons t q)) (f (vecClock z)) i/1).im ∧ (Raw16.shift H c' (Fin.cons s (Fin.cons t q)) (f (vecClock z)) i/1).im≤Real.pi:=by simpa [c',cap,Raw16.shift] using hz.2
    exact (on_box f (vecClock z) (hit _ hz.1) (by decide:0<1) H c' a' P _ (by simpa only [Nat.cast_one] using cap')).trans (read_fixed f H c a q t s z F G)
  let I:=Σj,Fin (atlas' j).size
  let m:I→ℕ:=fun u=>(analyticOrderAt (g0∘(W u.1).branch u.2) 0).toNat
  let I':={u:I // m u≠0}
  let slot:I' ↪ Σj, Fin (atlas' j).size:=⟨Subtype.val,Subtype.val_injective⟩
  have nz(i:I'):analyticOrderAt (g0∘(W i.val.1).branch i.val.2) 0≠⊤:=by
    intro e;apply i.property;change (analyticOrderAt _ _).toNat=0;rw [e];rfl
  have bound:=ord clockCoder pa t f0 g0 J e (by simpa only [h0] using di) atlas'
    (fun j=>(ga j).comp_of_eq (lineFrame_analytic _ _ _) (h0 j)) rawj I' slot (fun j=>m j)
    (fun j=>Nat.pos_of_ne_zero j.property) (fun i=>(ENat.natCast_toNat (nz i)).symm)
  have eq:(∑j,fullMass f0 g0 (x j))=∑u:I',m u:=by
    simp_rw [fun j=>fullMass_eq (W j) (ga j)]
    calc _=∑i:I,m i:=by symm;exact Fintype.sum_sigma ..
         _=_:=by
           have z : (∑i:{u:I // ¬m u≠0},m i)=0:=Finset.sum_eq_zero (fun i _=>not_ne_iff.mp i.property)
           simpa only [z,add_zero] using (Fintype.sum_subtype_add_sum_subtype (fun u:I=>m u≠0) m).symm
  exact eq.trans_le bound
end EAC.ResultI.Weighted15.Divisor16
end
