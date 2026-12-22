module
public import PfaffLambdaGeometry14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
variable {X Q : Type} [PseudoMetricSpace X] [ProperSpace X] [Zero X]
omit [ProperSpace X] [Zero X] in
theorem mono_hd {A:ℕ→Set X} (ha:Monotone A) (cp:IsCompact (closure (⋃i,A i))) :
    Tendsto (fun n=>hausdorffEDist (A n) (closure (⋃i,A i))) atTop (𝓝 0) := by
  apply hausdorff_of_approaches cp
  constructor
  · exact fun U _ h=>Eventually.of_forall (fun j=>(subset_iUnion A j).trans (subset_closure.trans h))
  rintro U op ⟨x,hx,hU⟩
  obtain ⟨y,hy,hyA⟩:=_root_.mem_closure_iff.mp hx U op hU
  obtain ⟨j,hj⟩:=mem_iUnion.mp hyA
  exact (eventually_ge_atTop j).mono (fun i hi=>⟨y,ha hi hj,hy⟩)

def radiusBank (W:Q→Set X) (p:Q×ℝ×ℝ) := W p.1 ∩ thickening p.2.2 (closedBall 0 p.2.1)
/-- The basic two-index Hausdorff class is closed under ordinary topological
closure. A fixed two-parameter clipping of the original bank suffices. An
unbounded moving diagonal is not passed through a compactness argument. -/
theorem Obtained.closure {W:Q→Set X} {S:Set X} (O:Obtained W S) :
    Obtained (radiusBank W) (closure S) := by
  classical
  obtain ⟨q,Z,b,cp,lim,inc,eq⟩:=O
  let R (i:ℕ):ℝ:=i+2
  let rad (i n:ℕ):=R i-tubeRadius n
  let A (i n:ℕ):=Z n∩closedBall (0:X) (rad i n)
  let T (i:ℕ):=_root_.closure (S∩ball (0:X) (R i))
  have rdec:Antitone tubeRadius:=by
    intro i j h;apply one_div_le_one_div_of_le (by positivity : 0<(i:ℝ)+1);exact_mod_cast Nat.add_le_add_right h 1
  have grow (i):Monotone (A i):=fun a b hab=>inter_subset_inter (inc hab) (closedBall_subset_closedBall (sub_le_sub_left (rdec hab) _))
  have all (i) : (⋃n,A i n)=S∩ball (0:X) (R i) := by
    ext x;constructor
    · intro hx;obtain ⟨n,hz,hr⟩:=mem_iUnion.mp hx
      have small:=radius_pos n
      refine ⟨eq ▸ mem_iUnion.mpr ⟨n,hz⟩,?_⟩
      change dist x 0<R i;change dist x 0≤R i-tubeRadius n at hr;linarith
    rintro ⟨hx,hr⟩;obtain ⟨n,hn⟩:=mem_iUnion.mp (eq ▸ hx)
    have pos:0<R i-dist x 0:=sub_pos.mpr hr
    obtain ⟨k,hk⟩:=exists_nat_one_div_lt pos
    refine mem_iUnion.mpr ⟨max n k,inc (le_max_left ..) hn,?_⟩
    change dist x 0≤R i-tubeRadius (max n k)
    have hk':tubeRadius k<R i-dist x 0:=hk
    have mp:=rdec (le_max_right n k);linarith
  have compactT (i):IsCompact (T i):=(isCompact_closedBall (0:X) (R i)).of_isClosed_subset isClosed_closure
    (closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall)
  have outer (i):Tendsto (fun n=>hausdorffEDist (A i n) (T i)) atTop (𝓝 0) := by
    have h:=mono_hd (grow i) (all i ▸ compactT i)
    simpa only [all,T] using h
  choose j _ hj using fun n=>tube_subsequence (cp n) (lim n)
  have approx (i n):∃l,hausdorffEDist
      (radiusBank W (q n (j n l),rad i n,tubeRadius l)) (A i n)≤ENNReal.ofReal (tubeRadius n) :=
    ((ENNReal.tendsto_nhds_zero.mp (hj n _ (isClosed_closedBall (x:=0) (ε:=rad i n))) _
      (ENNReal.ofReal_pos.mpr (radius_pos n)))).exists
  choose l hl using approx
  let sel (i n):Q×ℝ×ℝ:=(q n (j n (l i n)),rad i n,tubeRadius (l i n))
  have off (i):Tendsto (fun n=>hausdorffEDist (radiusBank W (sel i n)) (A i n)) atTop (𝓝 0) := by
    have zs:Tendsto (fun n=>ENNReal.ofReal (tubeRadius n)) atTop (𝓝 0):=by simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp radius_zero
    exact ENNReal.tendsto_nhds_zero.mpr fun ε he=>(ENNReal.tendsto_nhds_zero.mp zs ε he).mono fun n hn=>(hl i n).trans hn
  refine ⟨sel,T,fun i n=>(b n _).subset inter_subset_left,compactT,fun i=>?_,?_,?_⟩
  · have zs:Tendsto (fun n=>hausdorffEDist (radiusBank W (sel i n)) (A i n)+hausdorffEDist (A i n) (T i)) atTop (𝓝 0):=by simpa using (off i).add (outer i)
    exact ENNReal.tendsto_nhds_zero.mpr fun ε he=>(ENNReal.tendsto_nhds_zero.mp zs ε he).mono fun n hn=>(hausdorffEDist_triangle (t:=A i n)).trans hn
  · exact fun i j hij=>closure_mono (inter_subset_inter_right _ (ball_subset_ball (by dsimp [R];exact_mod_cast Nat.add_le_add_right hij 2)))
  ext x;constructor
  · intro hx;obtain ⟨n,hn⟩:=exists_nat_gt (dist x (0:X))
    have mem:x∈ball (0:X) (R n):=by change dist x 0<(n:ℝ)+2;linarith
    apply mem_iUnion.mpr;refine ⟨n,_root_.mem_closure_iff.mpr ?_⟩
    intro V o hv
    obtain ⟨y,⟨hy,bh⟩,sy⟩:=_root_.mem_closure_iff.mp hx _ (o.inter isOpen_ball) ⟨hv,mem⟩
    exact ⟨y,hy,sy,bh⟩
  exact fun h=>by obtain ⟨i,hi⟩:=mem_iUnion.mp h;exact closure_mono inter_subset_left hi
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
end
