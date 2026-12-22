module
public import CharbonnelUltra14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
variable {d:ℕ} {Q X:Type} [TopologicalSpace X]
theorem across_frontier {A U:Set X} (con:IsPreconnected U)
 (yes:(U∩A).Nonempty) (no:(U∩Aᶜ).Nonempty) : (frontier A∩U).Nonempty:=by
 by_contra bad
 have sub:U⊆interior A∪interior Aᶜ:=by
   rw [←compl_frontier_eq_union_interior];exact fun z hu hf=>bad ⟨z,hf,hu⟩
 obtain ⟨y,yu,ya⟩:=yes
 have yi:y∈interior A:=(sub yu).resolve_right (fun hc=>interior_subset hc ya)
 have dis:Disjoint (interior A) (interior Aᶜ):=Set.disjoint_left.mpr (fun _ a b=>interior_subset b (interior_subset a))
 have inside:=con.subset_left_of_subset_union isOpen_interior isOpen_interior dis sub ⟨y,yu,yi⟩
 exact no.elim fun x hx=>hx.2 (interior_subset (inside hx.1))

abbrev doubleTop:Filter (ℕ×ℕ):=(atTop:Filter ℕ).curry atTop
theorem doubleTop_nonempty:doubleTop.NeBot:=by
 rw [neBot_iff,Ne,←empty_mem_iff_bot]
 intro bad
 change ∀ᶠ i:ℕ in atTop,∀ᶠ j:ℕ in atTop,(i,j)∈(∅:Set (ℕ×ℕ)) at bad
 obtain ⟨_,z⟩:=bad.exists;obtain ⟨_,z'⟩:=z.exists;exact z'

/-- Every neighborhood of a boundary point of the two-index obtained limit
eventually crosses the boundary of its approximants in the iterated filter:
this does not require the obtained set, or the approximants, to be closed. -/
theorem frontier_repeated {S:Set (Space d)} {W:Q→Set (Space d)} {q:ℕ→ℕ→Q} {Z:ℕ→Set (Space d)}
 (cp:∀i,IsCompact (Z i)) (hd:∀i,Tendsto (fun j=>hausdorffEDist (W (q i j)) (Z i)) atTop (𝓝 0))
 (mo:Monotone Z) (eq:S=⋃i,Z i) :
 frontier S ⊆ meetLimit doubleTop (fun ij=>frontier (W (q ij.1 ij.2))) := by
 intro x hx U op mem
 obtain ⟨r,pr,inc⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds mem)
 let V:=ball x r
 have xv:x∈V:=mem_ball_self pr
 rw [frontier_eq_closure_inter_closure] at hx
 obtain ⟨z,zv,zs⟩:=_root_.mem_closure_iff.mp hx.1 V isOpen_ball xv
 obtain ⟨y,yv,yn⟩:=_root_.mem_closure_iff.mp hx.2 V isOpen_ball xv
 obtain ⟨i₀,zi⟩:=mem_iUnion.mp (eq ▸ zs)
 change ∀ᶠ i:ℕ in atTop,∀ᶠ j:ℕ in atTop,(frontier (W (q i j))∩U).Nonempty
 filter_upwards [eventually_ge_atTop i₀] with i hi
 have zc:z∈Z i:=mo hi zi
 have yc:y∉Z i:=fun h=>yn (eq.symm ▸ mem_iUnion.mpr ⟨i,h⟩)
 have up:=Many14.approaches_of_hausdorff (cp i) (hd i)
 have uy:Z i⊆({y}:Set (Space d))ᶜ:=by intro a ha eq';rw [Set.mem_singleton_iff] at eq';exact yc (eq' ▸ ha)
 filter_upwards [up.2 V isOpen_ball ⟨z,zc,zv⟩,up.1 {y}ᶜ isClosed_singleton.isOpen_compl uy] with j h k
 have cross:=across_frontier (A:=W (q i j)) (convex_ball x r).isPreconnected
     (by rwa [inter_comm]) ⟨y,yv,fun h=>k h rfl⟩
 exact cross.mono (inter_subset_inter_right _ inc)

/-- A fixed thin envelope bank for the boundaries of a primitive family
automatically gives a closed thin *positive, actually obtained* envelope for
the boundary of every two-index Hausdorff limit in its full class. -/
theorem positive_envelope {W E:Q→Set (Space d)} (cut:CutPieces E) (small:∀q,IsNowhereDense (E q))
 (edge:∀q,frontier (W q)⊆E q) {S:Set (Space d)} (O:Many14.Obtained W S) :
 ∃D:Set (Space d),Many14.Obtained (fun p:Q×ℝ=>E p.1∩closedBall (0:Space d) p.2) D ∧
 IsClosed D ∧ IsNowhereDense D ∧ frontier S⊆D := by
 classical
 obtain ⟨q,Z,_,cp,hd,mo,eq⟩:=O
 have :doubleTop.NeBot:=doubleTop_nonempty
 let u:=Ultrafilter.of doubleTop
 let p (i:ℕ×ℕ):=q i.1 i.2
 let D:=meetLimit u (fun i=>E (p i))
 have cl:IsClosed D:=meetLimit_closed .. 
 refine ⟨D,ultra_obtained E p u,cl,cl.isNowhereDense_iff.mpr ?_,?_⟩
 · apply thin_lower_limit (p:=p) (f:=(u:Filter (ℕ×ℕ))) cut
   · rintro V op ⟨x,hx,xv⟩;exact hx V op xv
   exact Eventually.of_forall fun j=>small _
 · intro x hx V op xm
   exact ((frontier_repeated cp hd mo eq hx V op xm).filter_mono (Ultrafilter.of_le doubleTop)).mono
     (fun i hit=>hit.mono (inter_subset_inter_left _ (edge (p i))))
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
end
