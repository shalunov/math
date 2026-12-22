module
public import StrictFirstCanonicalSlice16
public import StrictFirstCoefficientCost16
@[expose] public section
noncomputable section
set_option maxHeartbeats 900000
open Set Filter Topology Algebra Polynomial Matrix Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Spread Wronskian16 Count.HP.Path.Relative.Slab
variable {n k N:ℕ}{V:Set (Point n)}(w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime](c:ℂ)(B:Rows k n)
theorem physical_column_forms {G H P:LaurentRing (Jfield V) k}(data:PhysicalColumns w c B G H P N):
    ∃off:Row k,∃X C:Fin N→LaurentRing (Jfield V) k,∃h:Ring w,h≠0 ∧∀z:Vec 3,Nonempty (PlaneArc w c z)→atom w c z h 0≠0→
      (physicalValue w c z B P=ᶠ[𝓝[≠] (0:ℂ)] (fun s=>Complex.exp (phase w c z B off s)*actual (fun i=>physicalValue w c z B (X i)) s)) ∧
      (physicalValue w c z B G 0=0→∀i,physicalValue w c z B (X i) 0=physicalValue w c z B (C i) 0*physicalValue w c z B H 0):=by
  obtain ⟨off,X,C,h,hn,hit⟩:=data;refine ⟨off,X,C,h,hn,?_⟩
  rintro z ⟨j⟩ good
  have ringread:=(j.read_all w c z (k:=k)).self_of_nhds
  obtain ⟨wr,ctr⟩:=hit ⟨z,j⟩ (fun ne=>good ((ringread.1 h).symm.trans ne))
  have read(T):=j.physical_value w c z B T
  have jets:=Filter.eventually_all.mpr fun i:Fin N=>Filter.eventually_all.mpr fun l:Fin N=>(read (X i)).iteratedDeriv l.val
  constructor
  · apply ((read P).symm.filter_mono nhdsWithin_le_nhds).trans (wr.trans ?_)
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [j.read_all w c z (k:=k),jets] with s h a
    rw [h.2 B off];congr 1;unfold actual;congr 1;ext i l;exact a i l
  · intro zero i
    rw [←(read (X i)).self_of_nhds,←(read (C i)).self_of_nhds,←(read H).self_of_nhds]
    exact ctr ((read G).self_of_nhds.trans zero) i
theorem physical_coefficient_floor {P:LaurentRing (Jfield V) k}(big:LargeJet w c B P):
    ∃J:ℕ,0<J ∧∃h g:Ring w,h≠0 ∧g≠0 ∧∃m:ℕ,∃marks:Fin m→Ring w×Ring w,∀H:ℝ,0≤H→
      ∃E>0,∀ᶠD:ℝ in atTop,∀z:Vec 3,Nonempty (PlaneArc w c z)→atom w c z h 0≠0→
        exp (-D)≤‖atom w c z g 0‖→(∀i,‖atom w c z (marks i).1 0‖≤exp D∧‖atom w c z (marks i).2 0‖≤exp D)→
        (∀r∈P.coeff.support,‖phase w c z B r 0‖≤H*D)→∃i:Fin J,exp (-E*D)<‖iteratedDeriv i.val (physicalValue w c z B P) 0/(i.val.factorial:ℂ)‖:=by
  obtain ⟨J,pos,T,h,g,hn,gn,m,marks,ok⟩:=big
  refine ⟨J,pos,h,g,hn,gn,m,marks,?_⟩;intro H hp
  obtain ⟨E,ep,co⟩:=EACJensen16.remove_newton_normalization J m H hp
  refine ⟨E,ep,?_⟩;filter_upwards [co,eventually_gt_atTop (0:ℝ)] with D bound dp
  rintro z ⟨j⟩ cut low upper size
  have er:=(j.read_all w c z (k:=k)).self_of_nhds
  obtain ⟨_,r,_,i,hi⟩:=ok ⟨z,j⟩ (by rwa [er.1]) (exp D) (one_le_exp dp.le) (by rwa [er.1,one_div,←exp_neg]) (by simpa only [er.1] using upper)
  let a:Row k:=(T r).val
  have re:=er.2 B a
  have zf:=j.physical_value w c z B P
  refine ⟨i,bound _ _ ((neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (size a (T r).property))) i ?_⟩
  change _<‖iteratedDeriv i.val (fun s=>(exp (-(j.η 0 (regRow _ (rowBlock B a))).re):ℂ)*valOn w c B P ⟨z,j⟩ s) 0‖ at hi
  rw [re] at hi
  have eq : (fun s=>(exp (-(phase w c z B a 0).re):ℂ)*valOn w c B P ⟨z,j⟩ s)
      =ᶠ[𝓝 (0:ℂ)] fun s=>(exp (-(phase w c z B a 0).re):ℂ)*physicalValue w c z B P s := zf.mono fun s eq=>congrArg _ eq
  exact hi.trans_eq (congrArg norm (eq.iteratedDeriv_eq i.val))
end EAC.ResultI.Weighted15.Leaf16.First
end
