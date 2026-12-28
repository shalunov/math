import IU4102RowRepairParent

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


/-- A closed one-pair extension determines its target parent before the
new temporary completion is chosen. The old action sends the requested
source to an unused slot in precisely that parent fibre. -/
theorem repairSlot (act : Action s U) (old : Holds s U w) (ar : active s.P r)
    (sh : Shape s (appendPair w (cp r m) (cp r b)))
    (unused : ¬ TargetUsed w (cp r b)) :
    ∃ a : N M, IU4102.rel U (rank s.P.I r) m.v a.v ∧ ¬ TargetUsed w (cp r a) ∧
      Siblings M.omega s.P.a s.L s.W (rank s.P.I r) a.v b.v := by
  have ra := active_mem ar
  let v := appendPair w (cp r m) (cp r b)
  have hit : Meets v (cp r m) (cp r b) := (meets_append _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)
  obtain ⟨y,my⟩ := act.defined ra m.ok
  let a : N M := ⟨y,(act.types my).2.2⟩
  refine ⟨a,my,?_,?_⟩
  · rintro ⟨p,pa⟩
    have pv := meets_mono (append_pre w (cp r m) (cp r b)) pa
    have eq : lo p = r := (sh.1.2.1 _ _ pv).trans (lo_cp _ _)
    have u := old p _ pa _ ra (eq.symm ▸ ar)
    rw [hi_cp] at u
    have ep : p = cp r m := (IU4101DenseMixed.pair_split p).symm.trans (by
      rw [eq,show hi p = m from N.ext (act.distinct u my)])
    have same := (sh.1.1 _ _ _ _ pv hit).mp ep
    exact unused ⟨_,same ▸ pa⟩
  apply Siblings.symm
  apply siblingsOfParent s
  intro j n par
  have ja := s.trees.height.1 _ ra _ (s.trees.parentType par).1
  have used : TargetUsed v (cp (rankIndex s.P (rank s.P.I r)) b) :=
    by rw [rank_index_read ar]; exact ⟨_,hit⟩
  obtain ⟨⟨p,pn⟩,lt⟩ := targetParent sh ra used par
  have same : lo p = rankIndex s.P j := (sh.1.2.1 _ _ pn).trans (lo_cp _ _)
  have jEq := (rank_index_actual (P:=s.P) ja).1
  have prev : Meets w p (cp (rankIndex s.P j) n) := by
    rcases (meets_append _ _ _ _ _).mp pn with h|⟨_,eq⟩
    · exact h
    have jr := jEq.symm.trans (congrArg (rank s.P.I) (cp_inj eq).1)
    exact (ne_of_lt lt (congrArg (IU4101ActualAddressDepth.depth s.P.a s.L) jr)).elim
  have pin : IU4102.val s.P.I j (lo p).v := by
    rw [same,← jEq,rank_index_read (rank_index_actual ja).2]
    exact (rank_index_actual ja).2
  have pm := old _ _ prev j ja pin
  rw [hi_cp] at pm
  have par' := (sh.1.2.2 _ _ _ _ hit pn).mpr (by
    unfold Parent
    rw [lo_cp,hi_cp,lo_cp,hi_cp,jEq]
    exact par)
  unfold Parent at par'
  rw [lo_cp,hi_cp,same,jEq] at par'
  exact (act.parent _ _ _ _ _ _ my pm).mp par'

theorem appendHolds (old : Holds s U w) (mv : IU4102.rel U (rank s.P.I r) m.v b.v) :
    Holds s U (appendPair w (cp r m) (cp r b)) := by
  intro p q pq i ia ip
  rcases (meets_append _ _ _ _ _).mp pq with h|⟨rfl,rfl⟩
  · exact old _ _ h i ia ip
  rw [lo_cp] at ip
  rw [hi_cp,hi_cp,← (active_read (P:=s.P) ip).1]
  exact mv

variable (G : Start s) {B C : M.obj} {m' a' b' : N M}

theorem Start.Paired.amend (pair : G.Paired R T)
    (sh : Shape s w) (sv : Shape s v) (old : Holds s R w) (old' : Holds s T v)
    (repair : G.layout.Actions B C) (fix : FixTargets s B w) (fix' : FixTargets s C v) :
    ∃ R' T', G.Paired R' T' ∧ Holds s R' w ∧ Holds s T' v ∧
      ActionComposite R B R' ∧ ActionComposite T C T' := by
  obtain ⟨R',T',p,one,two⟩ := Start.Paired.nextPair G pair repair
  exact ⟨R',T',p,fix.retain sh old one,fix'.retain sv old' two,one,two⟩

theorem Start.Paired.amendLeft (pair : G.Paired R T)
    (sh : Shape s w) (sv : Shape s v) (old : Holds s R w) (old' : Holds s T v)
    (repair : G.layout.Actions B C) (fix : FixTargets s B w) (fix' : FixTargets s C v)
    (ma : IU4102.rel R (rank s.P.I r) m.v a.v) (ab : IU4102.rel B (rank s.P.I r) a.v b.v) :
    G.Done (appendPair w (cp r m) (cp r b)) v := by
  obtain ⟨R',T',p,u,v,one,_⟩ := Start.Paired.amend G pair sh sv old old' repair fix fix'
  exact ⟨R',T',p,appendHolds u ((one _ _ _).mpr ⟨_,ma,ab⟩),v⟩

theorem Start.Paired.amendBoth (pair : G.Paired R T)
    (sh : Shape s w) (sv : Shape s v) (old : Holds s R w) (old' : Holds s T v)
    (repair : G.layout.Actions B C) (fix : FixTargets s B w) (fix' : FixTargets s C v)
    (ma : IU4102.rel R (rank s.P.I r) m.v a.v) (ab : IU4102.rel B (rank s.P.I r) a.v b.v)
    (ma' : IU4102.rel T (rank s.P.I r) m'.v a'.v) (ab' : IU4102.rel C (rank s.P.I r) a'.v b'.v) :
    G.Done (appendPair w (cp r m) (cp r b)) (appendPair v (cp r m') (cp r b')) := by
  obtain ⟨R',T',p,u,v,one,two⟩ := Start.Paired.amend G pair sh sv old old' repair fix fix'
  exact ⟨R',T',p,appendHolds u ((one _ _ _).mpr ⟨_,ma,ab⟩),
    appendHolds v ((two _ _ _).mpr ⟨_,ma',ab'⟩)⟩

theorem Start.Paired.appendUpper (pair : G.Paired R T)
    (sh : Shape s w) (sv : Shape s v) (old : Holds s R w) (old' : Holds s T v)
    (ar : active s.P r) (jr : M.mem G.layout.j (rank s.P.I r))
    (unused : ¬ TargetUsed w (cp r b)) (next' : Shape s (appendPair w (cp r m) (cp r b))) :
    G.Done (appendPair w (cp r m) (cp r b)) v := by
  obtain ⟨a,ma,ua,sib⟩ := repairSlot pair.1 old ar next' unused
  obtain ⟨B,C,rep,fix,fix',ab,_⟩ := G.layout.upperRepair sh v (active_mem ar) jr sib
    (by rwa [rank_index_read ar]) (by rwa [rank_index_read ar])
  exact Start.Paired.amendLeft G pair sh sv old old' rep fix fix' ma ab

/-- Below the split, the two source slots are paired by their common
image under the two original actions. A single exchange therefore
amends the two target words at once. -/
theorem Start.Paired.appendLower (ad : IU4102.AD M.omega) (pair : G.Paired R T)
    (sh : Shape s w) (sv : Shape s v) (old : Holds s R w) (old' : Holds s T v)
    (same : ∀ q : N M, M.mem (rank s.P.I (lo q)) G.layout.k → (TargetUsed w q ↔ TargetUsed v q))
    (ar : active s.P r) (rk : M.mem (rank s.P.I r) G.layout.k)
    (unused : ¬ TargetUsed w (cp r b)) (next' : Shape s (appendPair w (cp r m) (cp r b)))
    (mx : IU4102.rel G.A₀ (rank s.P.I r) m.v x) (mx' : IU4102.rel G.A₁ (rank s.P.I r) m'.v x) :
    G.Done (appendPair w (cp r m) (cp r b)) (appendPair v (cp r m') (cp r b)) := by
  obtain ⟨a,ma,ua,sib⟩ := repairSlot pair.1 old ar next' unused
  have ma' : IU4102.rel T (rank s.P.I r) m'.v a.v := by
    obtain ⟨_,_,_,_,both,one,two⟩ := pair
    obtain ⟨u,mu,ub⟩ := (one _ _ _).mp ma
    cases G.left.per.single mx mu
    exact (two _ _ _).mpr ⟨_,mx',(both.prefixBank _ rk _ _).mp ub⟩
  obtain ⟨B,C,rep,fix,fix',ab,ab'⟩ := G.layout.lowerRepair ad sh sv same rk sib
    (by rwa [rank_index_read ar]) (by rwa [rank_index_read ar])
  exact Start.Paired.amendBoth G pair sh sv old old' rep fix fix' ma ab ma' ab'

#print axioms repairSlot
#print axioms Start.Paired.amend
#print axioms Start.Paired.amendLeft
#print axioms Start.Paired.amendBoth
#print axioms Start.Paired.appendUpper
#print axioms Start.Paired.appendLower
end IU4102Physical
