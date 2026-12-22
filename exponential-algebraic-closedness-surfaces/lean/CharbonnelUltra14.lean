module
public import CharbonnelLimitThin14
public import Mathlib.Order.Filter.Curry
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
variable {d:ℕ} {ι X:Type} [TopologicalSpace X]
def meetLimit (f:Filter ι) (F:ι→Set X):Set X:=
  {x|∀U,IsOpen U→x∈U→∀ᶠ i in f,(F i∩U).Nonempty}

theorem limit_mono {f:Filter ι} {A B:ι→Set X} (h:∀i,A i⊆B i):meetLimit f A⊆meetLimit f B:=
 fun _ hx U op mem=>(hx U op mem).mono (fun i=>Nonempty.mono (inter_subset_inter_left _ (h i)))

theorem meetLimit_closed (f:Filter ι) (F:ι→Set X):IsClosed (meetLimit f F):=by
 rw [←isOpen_compl_iff,isOpen_iff_forall_mem_open]
 intro x hx
 change ¬∀U,IsOpen U→x∈U→∀ᶠ i in f,(F i∩U).Nonempty at hx
 push Not at hx
 obtain ⟨U,op,mem,bad⟩:=hx
 exact ⟨U,fun z hz H=>bad ((H U op hz).mono (fun _ h=>h.ne_empty)),op,mem⟩

theorem meet_clip {f:Filter ι} [f.NeBot] {F:ι→Set X} {C:Set X}
    (cl:IsClosed C) (sub:∀i,F i⊆C) : meetLimit f F ⊆ C := by
 intro x hx;by_contra no
 obtain ⟨i,y,hy,hno⟩:=(hx Cᶜ cl.isOpen_compl no).exists
 exact hno (sub i hy)

/-- The ultralimit of uniformly compactly bounded sets really is a Hausdorff
limit (sets may be empty or not closed). -/
theorem compact_ultra {u:Ultrafilter ι} {F:ι→Set (Space d)} {C:Set (Space d)} (cp:IsCompact C)
    (sub:∀i,F i⊆C) :
    IsCompact (meetLimit u F) ∧ Tendsto (fun i=>hausdorffEDist (F i) (meetLimit u F)) u (𝓝 0) := by
 classical
 have ck:=cp.of_isClosed_subset (meetLimit_closed u F) (meet_clip cp.isClosed sub)
 refine ⟨ck,Many14.hausdorff_of_approaches ck ⟨?_,?_⟩⟩
 · intro U op inc
   let D:=C \ U
   have compactD:IsCompact D:=cp.diff op
   have loc (z:D):∃O,IsOpen O ∧ z.val∈O ∧ ∀ᶠ i in u,¬(F i∩O).Nonempty:=by
     have notin:z.val∉meetLimit u F:=fun h=>z.prop.2 (inc h)
     change ¬∀O,IsOpen O→z.val∈O→∀ᶠ i in u,(F i∩O).Nonempty at notin
     push Not at notin
     obtain ⟨O,oo,zm,fr⟩:=notin
     exact ⟨O,oo,zm,fr.mono (fun _ h=>fun nne=>nne.ne_empty h)⟩
   choose O oO zO skip using loc
   obtain ⟨t,cov⟩:=compactD.elim_finite_subcover O oO (fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,zO _⟩)
   have all:∀ᶠ i in u,∀w∈t,¬(F i∩O w).Nonempty:=t.eventually_all.mpr (fun w _=>skip w)
   filter_upwards [all] with i hi z hz
   by_contra nz
   obtain ⟨w,hw,hO⟩:=mem_iUnion₂.mp (cov (show z∈D from ⟨sub i hz,nz⟩))
   exact hi w hw ⟨z,hz,hO⟩
 · rintro U op ⟨z,hz,zu⟩;exact hz U op zu

/-- Any nondefinable ultrafilter choice of a moving family gives a member of
the actual two-sequence Hausdorff basic class, using a single clipping radius
parameter on the original family. -/
theorem ultra_obtained {Q:Type} (W:Q→Set (Space d)) (q:ι→Q) (u:Ultrafilter ι):
 Many14.Obtained (fun t:Q×ℝ=>W t.1 ∩ closedBall (0:Space d) t.2) (meetLimit u (fun i=>W (q i))) := by
 classical
 let F (i:ℕ) (j:ι):=W (q j)∩closedBall (0:Space d) (i:ℝ)
 let C (i:ℕ):=meetLimit u (F i)
 have cert (i:ℕ):=compact_ultra (u:=u) (isCompact_closedBall (0:Space d) (i:ℝ))
     (show ∀j,F i j⊆closedBall (0:Space d) (i:ℝ) from fun _=>inter_subset_right)
 have ap (i n:ℕ):∃j,hausdorffEDist (F i j) (C i)≤ENNReal.ofReal (Many14.tubeRadius n):=
     (ENNReal.tendsto_nhds_zero.mp (cert i).2 _ (ENNReal.ofReal_pos.mpr (Many14.radius_pos n))).exists
 choose j hj using ap
 refine ⟨fun i n=>(q (j i n),(i:ℝ)),C,fun i n=>isBounded_closedBall.subset inter_subset_right,fun i=>(cert i).1,?_,?_,?_⟩
 · intro i;apply ENNReal.tendsto_nhds_zero.mpr;intro ε pe
   have zero:Tendsto (fun n=>ENNReal.ofReal (Many14.tubeRadius n)) atTop (𝓝 0):=by
     simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp Many14.radius_zero
   exact (ENNReal.tendsto_nhds_zero.mp zero ε pe).mono fun n hn=>(hj i n).trans hn
 · exact fun i h ih=>limit_mono fun _=>inter_subset_inter_right _ (closedBall_subset_closedBall (by exact_mod_cast ih))
 · ext x;constructor
   · intro hx
     obtain ⟨i,hi⟩:=exists_nat_gt (dist x (0:Space d))
     apply mem_iUnion.mpr;refine ⟨i,fun V op vm=>?_⟩
     filter_upwards [hx (V∩ball (0:Space d) (i:ℝ)) (op.inter isOpen_ball) ⟨vm,hi⟩] with j h
     obtain ⟨z,hz,v,bl⟩:=h;exact ⟨z,⟨hz,ball_subset_closedBall bl⟩,v⟩
   intro hx;obtain ⟨i,hi⟩:=mem_iUnion.mp hx
   exact limit_mono (A:=F i) (fun _=>inter_subset_left) hi

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
end
