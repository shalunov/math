module
public import StrictFirstPacketMarks16
public import StrictFirstSliceCluster16
public import StrictFirstFiniteClock16
public import StrictFirstTimeSeparation16
@[expose] public section
noncomputable section
set_option maxHeartbeats 900000
open Set Filter Topology Algebra Polynomial Matrix Metric Real MeromorphicOn
open scoped Classical NNReal ENNReal
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Spread Wronskian16 Count.HP.Path.Relative.Slab
variable {n k:ℕ}{V:Set (Point n)}(w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime](v:Fin 2→ℝ)(B:Rows k n)
def ChargedSlice (δ:ℝ)(c:ℂ)(N:ℕ)(G H P:LaurentRing (Jfield V) k)(extra:Ring w):Prop:=
    ∃h:Ring w,h≠0 ∧∃a>0,∃Q>0,∀m:ℕ,∀ᶠt:ℂ in 𝓝[≠] 0,∀z∈ball (center v) δ,z 0=t→
      exp (-(m:ℝ)*depth t)≤‖atom w c z h 0‖→
      atom w c z extra 0≠0 ∧ (physicalValue w c z B G 0=0→‖physicalValue w c z B H 0‖≤exp (-Q*lineScale w.a t)→
        ∃e∈Icc a (a+1),(N:ℤ)≤∑ᶠs,divisor (physicalValue w c z B P) (closedBall 0 (exp (-e*lineScale w.a t))) s)
theorem charged_aperture (sf:Surface V)(base:w.onBase)(vi:imagCenter v∈w.O)(ord:∀i j,(B*w.H) i j≠0→scaleWeights w j≤w.a):
    ∃δ>0,∀c:ℂ,∀{N:ℕ},∀{G H P:LaurentRing (Jfield V) k},PhysicalColumns w c B G H P (N+1)→LargeJet w c B P→
       ∀extra:Ring w,extra≠0→ChargedSlice w v B δ c (N+1) G H P extra:=by
  classical
  obtain ⟨R,rp,costs⟩:=first_collar w v vi B ord
  obtain ⟨O,on,oo,arc⟩:=physical_line_arc sf w base v vi
  obtain ⟨l,lp,inO⟩:=Metric.mem_nhds_iff.mp on
  let δ:=min R l
  refine ⟨δ,lt_min rp lp,?_⟩;intro c N G H P sys jets extra en
  obtain ⟨ρ,pp,hol,bd,ph⟩:=costs c
  obtain ⟨off,X,C,h,g,hn,gn,m',marks,cluster⟩:=slice_cluster w c B sys jets
  obtain ⟨pol,rows,ex,hh,gg,ofr,mrk,packet⟩:=finite_packet w P X C B off extra h g marks
  obtain ⟨h₀,h₀n,safe⟩:=finite_clock_disc w c pp (ball (center v) R) bd (fun z hz nt ts s hs=>(hol z hz nt ts s (ball_subset_ball (by linarith) hs)).1) pol
  choose K kp size using ph
  let S:=∑i:↥rows,K i.val
  have sp:0≤S:=Finset.sum_nonneg fun i _=>(kp i.val).le
  obtain ⟨a,ap,Q,qp,cost⟩:=cluster S sp
  refine ⟨h₀,h₀n,a,ap,Q,qp,?_⟩;intro m
  obtain ⟨T,tp,ok⟩:=safe m
  obtain ⟨ltop,dtop,rates⟩:=time_separation w.pos T
  filter_upwards [ltop.eventually ok,dtop.eventually cost,rates] with t ok cost rates
  intro z hz he prev;have nz:z 0≠0:=he ▸ rates.1
  have tiny:‖z 0‖≤1:=he ▸ rates.2.1
  have reach:z∈ball (center v) R:=ball_subset_ball (min_le_left ..) hz
  have realArc:=arc z (inO (ball_subset_ball (min_le_right ..) hz)) nz c
  have zz:lineLog z=depth t:=by unfold lineLog depth;rw [he]
  obtain ⟨r,rpos,rad,cr,gc⟩:=ok z reach nz tiny zz realArc prev
  have dr:exp (-lineScale w.a t)≤r:=le_trans (exp_le_exp.mpr (by rw [neg_mul];linarith [rates.2.2])) rad
  have upr(s)(hs:s∈closedBall (0:ℂ) (2*r))(p)(hp:p∈pol):
      ‖atom w c z p s‖≤exp (lineScale w.a t) ∧(p≠0→exp (-lineScale w.a t)≤‖atom w c z p s‖):=by
    have j:=gc s hs p hp;refine ⟨j.1.trans (exp_le_exp.mpr rates.2.2),fun n=>le_trans ?_ (j.2 n)⟩;apply exp_le_exp.mpr;rw [neg_mul];linarith [rates.2.2]
  have inc:closedBall (0:ℂ) (2*r)⊆ball 0 (4*ρ):=closedBall_subset_ball (by linarith)
  have size'(s)(hs:s∈closedBall (0:ℂ) (2*r))(i)(hi:i∈rows):‖phase w c z B i s‖≤S*lineScale w.a t:=by
    have ki:K i≤S:=Finset.single_le_sum (f:=fun i:↥rows=>K i.val) (fun a _=>(kp _).le) (Finset.mem_univ (⟨i,hi⟩:↥rows))
    have cmp:=size i z reach nz tiny s (inc hs);rw [he] at cmp
    exact cmp.trans (mul_le_mul_of_nonneg_right ki (inv_nonneg.mpr (pow_nonneg (norm_nonneg t) w.a)))
  have at₀:(0:ℂ)∈closedBall (0:ℂ) (2*r):=mem_closedBall_self (by positivity)
  have live(p)(hp:p∈pol)(pn:p≠0):atom w c z p 0≠0:=norm_ne_zero_iff.mp ((exp_pos _).trans_le ((upr 0 at₀ p hp).2 pn)).ne'
  have pk(s)(hs:s∈closedBall (0:ℂ) (2*r)):=packet (size' s hs) (upr s hs)
  refine ⟨live extra ex en,?_⟩;intro gz sm
  exact cost z ⟨r,rpos.le⟩ realArc dr (live _ hh hn) ((upr 0 at₀ g gg).2 gn)
    (fun i=>⟨(upr 0 at₀ _ (mrk i).1).1,(upr 0 at₀ _ (mrk i).2).1⟩)
    (fun s hs=>⟨(hol z reach nz tiny s (inc hs)).1,(hol z reach nz tiny s (inc hs)).2,
      size' s hs off ofr,(pk s hs).1,(pk s hs).2.1⟩)
    (pk 0 at₀).2.2 gz sm
end EAC.ResultI.Weighted15.Leaf16.First
end

