import IU4102SaturateBooking

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101FiniteBasis IU4101SignedBasis IU4101SingleMatching
open IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101MatchingCertificate
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension IU4101ClosedShapeCode
open IU4101NumericBorel IU4101CoreRequestSequence IU4101SignedDemandRoster IU4101SortedDemandClosure IU4101Fusion IU4101Lock IU4102.Native Classical
noncomputable section
namespace IU4102Physical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
variable {s : Setting M} {T R S' f g h : M.obj} {a b p q : N M}
variable {w' v' : N M}
variable (F : Layout s)

open IU4101ActualAddressDepth IU4101PhysicalConeAction IU4101LimitLocation
open IU4101SubtreeWordSwap IU4101ConeSupport
variable {u : M.obj} {h₀ : N M}

theorem usedAncestor (shape : Shape s w) (hit : TargetUsed w q) (ua : M.mem u s.P.a)
    (ha : active s.P h₀) (nh : IU4102.rel s.L u n.v (rank s.P.I h₀))
    (desc : DescendsThrough s.L s.W u (rank s.P.I h₀) n b (rank s.P.I (lo q)) (hi q)) :
    TargetUsed w (cp h₀ b) := by
  obtain ⟨p,pq⟩ := hit
  have same : lo p = lo q := shape.1.2.1 _ _ pq
  have ap := shape.2.2 _ _ pq
  rw [← same] at desc
  exact shape.2.1 _ _ pq _ (active_mem ap) ap _ ua _ _ _ ha nh desc

/-- Every proper ancestor of a copied slot lies below the split and
is the identical ancestor of the original opposite slot. -/
theorem Layout.counterAncestor (link : F.Counterpart q t) (aq : active s.P (lo q))
    (ua : M.mem u s.P.a) (nh : IU4102.rel s.L u n.v (rank s.P.I h₀))
    (desc : DescendsThrough s.L s.W u (rank s.P.I h₀) n b (rank s.P.I (lo q)) (hi q))
    (lt : n < depth s.P.a s.L (rank s.P.I (lo q))) :
    M.mem (rank s.P.I h₀) F.k ∧
    DescendsThrough s.L s.W u (rank s.P.I h₀) n b (rank s.P.I (lo t)) (hi t) := by
  obtain ⟨d,di,_,atN⟩ := desc
  rw [depth_read s.trees ua di] at lt
  have less := ladderStrict s.trees.ladders di nh lt
  constructor
  · rcases link.2 with ⟨ik,_⟩|⟨eq,_⟩|⟨eq,_⟩
    · exact (IU4103.ordMember s.trees.height F.ka).1 _ ik _ less
    · exact eq ▸ less
    rw [eq] at less
    rcases (F.ki _).mp less with hk|hk
    · exact hk
    have no := TripleRank.noOneTwo s.P.H s.P.hw s.zero s.trees.height
      (active_mem aq) (s.allocation _ _ _ nh) (s.allocation _ _ _ di)
    exact (no (.inl (by rw [hk,eq]; exact F.ki))).elim
  rw [← link.1]
  refine ⟨d,di,le_of_lt lt,?_⟩
  have eq := (siblingsIffAddress s _ _ _).mp (F.counterSiblings link) u d ua di
  have left := (slot_word_read s.trees ua di (hi q)).1
  have right := (slot_word_read s.trees ua di (hi t)).1
  have eq' := congrArg (fun p => IU4101SubtreeWordSwap.initial p (S n)) eq
  rw [nested_initial s.P.H left (le_of_lt (next d)) (Sle.mpr lt),
    nested_initial s.P.H right (le_of_lt (next d)) (Sle.mpr lt)] at eq'
  rwa [← eq']

theorem Layout.sweepShape (act : Action s U) (sh : Shape s w) (sv : Shape s v)
    (pre : Pre w w') (tags : TaggedRanks s w') (hold : Holds s U w')
    (origin : F.Origin w v w') (serve : F.Serves w' v) : Shape s w' := by
  have resp : IU4101FreezeRoster.Respects s.P U w' := by
    intro p q hit
    obtain ⟨same,ap⟩ := tags p q hit
    exact ⟨same,hold _ _ hit _ (active_mem ap) ap⟩
  obtain ⟨cons,par⟩ := IU4101FreezeRoster.respects_coherence act resp
  refine ⟨⟨cons,fun _ _ h => (tags _ _ h).1,par⟩,?_,fun _ _ h => (tags _ _ h).2⟩
  intro p q pq i _ ip u ua n h b ha nh desc
  obtain ⟨same,ap⟩ := tags p q pq
  change lo p = lo q at same
  have aq : active s.P (lo q) := same ▸ ap
  have ri : rank s.P.I (lo q) = i := by rw [← same]; exact (active_read ip).1
  rw [← ri] at desc
  rcases origin _ ⟨p,pq⟩ with old|⟨t,tv,link⟩
  · exact use_mono pre (usedAncestor sh old ua ha nh desc)
  rcases descend_cases s.trees ua nh desc with less|⟨eq,sb⟩
  · obtain ⟨hk,copy⟩ := F.counterAncestor link aq ua nh desc less
    exact F.servesBelow serve (by rw [lo_cp]; exact hk) (usedAncestor sv tv ua ha nh copy)
  have sameRank : lo q = h := N.ext (IU4103.unique s.P.index (eq ▸ aq) ha)
  rw [← sameRank,← sb,IU4101DenseMixed.pair_split]
  exact ⟨p,pq⟩

theorem Layout.sweepClosed (act : Action s U) (sh : Shape s w) (sv : Shape s v)
    (old : Holds s U w) :
    ∃ w', Pre w w' ∧ Shape s w' ∧ Holds s U w' ∧ F.Origin w v w' ∧ F.Serves w' v := by
  obtain ⟨u,p,tags,done,src,all⟩ := F.sweep act sh sv old
  exact ⟨u,p,F.sweepShape act sh sv p tags done src all,done,src,all⟩

#print axioms Layout.counterAncestor
#print axioms Layout.sweepShape
#print axioms Layout.sweepClosed
end IU4102Physical
