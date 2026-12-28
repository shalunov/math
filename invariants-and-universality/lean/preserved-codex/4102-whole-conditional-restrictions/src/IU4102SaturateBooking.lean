import IU4102SaturateSweep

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


theorem Layout.servesBelow (ok : F.Serves w v)
    (rk : M.mem (rank s.P.I (lo t)) F.k) (hit : TargetUsed v t) :
    TargetUsed w t := by
  obtain ⟨q,hq,link⟩ := ok t hit ⟨t,rfl,.inl ⟨rk,rfl⟩⟩
  have rst := link.2
  rw [link.1] at rst
  have same : hi q = hi t := by
    rcases rst with ⟨_,eq⟩|⟨eq,_⟩|⟨eq,_⟩
    · exact eq
    · exact (noSelfMem s.P.H _ (eq ▸ rk)).elim
    exact (IU4103.asymm s.P.H (IU4103.succMem F.ki) (eq ▸ rk)).elim
  have eq : q = t := (IU4101DenseMixed.pair_split q).symm.trans (by
    rw [link.1,same,IU4101DenseMixed.pair_split])
  exact eq ▸ hq

theorem Layout.counterShared (sh : SharedIndex F.c₀ F.c₁ m.v n.v) :
    F.Counterpart (cp (rankIndex s.P F.k) m) (cp (rankIndex s.P F.k) n) := by
  simp only [Layout.Counterpart,lo_cp,hi_cp,(rank_index_actual F.ka).1]
  exact ⟨trivial,.inr (.inl ⟨trivial,sh⟩)⟩

theorem Layout.servesShared (ok : F.Serves w v)
    (sh : SharedIndex F.c₀ F.c₁ m.v n.v) (hit : Mark s v F.k n) : Mark s w F.k m := by
  obtain ⟨q,hq,link⟩ := ok _ hit ⟨_,F.counterShared sh⟩
  have same : lo q = rankIndex s.P F.k := link.1.trans (lo_cp _ _)
  have rst := link.2
  rw [same,(rank_index_actual F.ka).1,hi_cp] at rst
  have val : SharedIndex F.c₀ F.c₁ (hi q).v n.v := by
    rcases rst with ⟨bad,_⟩|⟨_,good⟩|⟨eq,_⟩
    · exact (noSelfMem s.P.H _ bad).elim
    · exact good
    exact (noSelfMem s.P.H _ (eq ▸ IU4103.succMem F.ki)).elim
  obtain ⟨x,xm,xn⟩ := sh
  obtain ⟨y,yq,yn⟩ := val
  cases F.right.common.single _ _ _ xn yn
  have hm : hi q = m := N.ext (IU4103.unique F.left.common.labels yq xm)
  have eq : q = cp (rankIndex s.P F.k) m :=
    (IU4101DenseMixed.pair_split q).symm.trans (by rw [same,hm])
  rw [eq] at hq
  exact hq

theorem Layout.counterClass (ia : M.mem F.i s.P.a)
    (link : MemberPair F.p₀ F.p₁ F.q₀ F.q₁ m.v n.v) :
    F.Counterpart (cp (rankIndex s.P F.i) m) (cp (rankIndex s.P F.i) n) := by
  simp only [Layout.Counterpart,lo_cp,hi_cp,(rank_index_actual ia).1]
  exact ⟨trivial,.inr (.inr ⟨trivial,link⟩)⟩

theorem Layout.servesClass (ok : F.Serves w v) (ia : M.mem F.i s.P.a)
    (sh : SharedIndex F.q₀ F.q₁ x y) (hit : Touched s v F.i F.p₁ y) :
    Touched s w F.i F.p₀ x := by
  obtain ⟨n,used,ny⟩ := hit
  obtain ⟨m,mx⟩ := F.left.classes.covers x (sh.types F.left.sharedClasses F.right.sharedClasses).1
  let a : N M := ⟨m,(IU4103.typed F.left.classes.labels mx).1⟩
  obtain ⟨q,hq,link⟩ := ok _ used ⟨_,F.counterClass (m:=a) ia ⟨x,y,mx,ny,sh⟩⟩
  have same : lo q = rankIndex s.P F.i := link.1.trans (lo_cp _ _)
  have rst := link.2
  rw [same,(rank_index_actual ia).1,hi_cp] at rst
  have val : MemberPair F.p₀ F.p₁ F.q₀ F.q₁ (hi q).v n.v := by
    rcases rst with ⟨bad,_⟩|⟨eq,_⟩|⟨_,good⟩
    · exact (IU4103.asymm s.P.H (IU4103.succMem F.ki) bad).elim
    · exact (noSelfMem s.P.H _ (eq ▸ IU4103.succMem F.ki)).elim
    exact good
  obtain ⟨b,c,qb,nc,u,ub,uc⟩ := val
  obtain ⟨z,zx,zy⟩ := sh
  cases IU4103.unique F.right.classes.labels ny nc
  cases F.right.sharedClasses.single _ _ _ zy uc
  cases IU4103.unique F.left.sharedClasses.labels zx ub
  exact ⟨hi q,by unfold Mark; rwa [← same,IU4101DenseMixed.pair_split],qb⟩

theorem Layout.extendService (old : F.Serves w' v) (pre : Pre w w')
    (origin : F.turn.Origin v w v') : F.Serves w' v' := by
  intro t hit ex
  rcases origin _ hit with h|⟨q,hq,link⟩
  · exact old t h ex
  exact ⟨q,use_mono pre hq,F.turn.counterTurn link⟩

theorem Layout.servedBooked (left : F.Serves w v) (right : F.turn.Serves v w) : F.Booked w v :=
  ⟨fun _ rk => ⟨F.turn.servesBelow right rk,F.servesBelow left rk⟩,
    fun _ _ sh => ⟨F.turn.servesShared right (sharedTurn sh),F.servesShared left sh⟩,
    fun ia _ _ sh => ⟨F.turn.servesClass right ia (sharedTurn sh),F.servesClass left ia sh⟩⟩

#print axioms Layout.servesBelow
#print axioms Layout.servesShared
#print axioms Layout.servesClass
#print axioms Layout.extendService
#print axioms Layout.servedBooked
end IU4102Physical
