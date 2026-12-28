import IU4102RowRepairActive
import IU4102ExchangeAction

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


abbrev Swaps (s : Setting M) (i : M.obj) (a b : N M) (U : M.obj) :=
  ExchangeAction M.omega s.P.a s.L s.W i a.v b.v U

theorem exchangeFixes (sh : Shape s w) (swap : Swaps s i a b U)
    (ua : ¬ TargetUsed w (cp (rankIndex s.P i) a))
    (ub : ¬ TargetUsed w (cp (rankIndex s.P i) b)) : FixTargets s U w := by
  apply fixTargetsOfClosed sh swap.act
  intro r m y _ used my sib
  by_cases lo : M.mem r i
  · exact swap.before _ _ _ lo my
  by_cases eq : r = i
  · subst r
    rcases swap.swap _ _ my with ⟨ma,_⟩|⟨mb,_⟩|⟨_,_,ym⟩
    · exact (ua ((show m = a from N.ext ma) ▸ used)).elim
    · exact (ub ((show m = b from N.ext mb) ▸ used)).elim
    exact ym.symm
  exact fixedDigit s sib fun d => swap.beyond _ _ _ d lo eq my

theorem exchangeMoves (swap : Swaps s i a b U) (ia : M.mem i s.P.a) :
    IU4102.rel U i a.v b.v := by
  obtain ⟨y,ay⟩ := swap.act.defined ia a.ok
  have eq : y = b.v := by
    rcases swap.swap _ _ ay with ⟨_,yb⟩|⟨ab,ya⟩|⟨no,_⟩
    · exact yb
    · exact ya.trans ab
    exact (no rfl).elim
  exact eq ▸ ay

theorem fixesOfIdentity (act : Action s U)
    (id' : ∀ r x y, IU4102.rel U r x y → x = y) (w : N M) : FixTargets s U w := by
  intro r m ra _
  obtain ⟨x,mx⟩ := act.defined ra m.ok
  exact (id' _ _ _ mx).symm ▸ mx

variable (F : Layout s)

/-- The lower amendment only needs both endpoints to be free on both
sides. The other occupied target sets may differ. -/
theorem Layout.lowerUnused (ad : IU4102.AD M.omega) (sh : Shape s w) (sh' : Shape s v)
    (ik : M.mem i F.k) (sib : Siblings M.omega s.P.a s.L s.W i a.v b.v)
    (ua : ¬ TargetUsed w (cp (rankIndex s.P i) a))
    (ub : ¬ TargetUsed w (cp (rankIndex s.P i) b))
    (ua' : ¬ TargetUsed v (cp (rankIndex s.P i) a))
    (ub' : ¬ TargetUsed v (cp (rankIndex s.P i) b)) :
    ∃ U T, F.Actions U T ∧ FixTargets s U w ∧ FixTargets s T v ∧
      IU4102.rel U i a.v b.v ∧ IU4102.rel T i a.v b.v := by
  have ia := s.trees.height.1 F.k F.ka _ ik
  obtain ⟨R,swap⟩ := exchangeAction s.P.H s.trees ia a.ok b.ok sib
  have ab := exchangeMoves (s:=s) (a:=a) (b:=b) swap ia
  have old := exchangeFixes sh (a:=a) (b:=b) swap ua ub
  have old' := exchangeFixes sh' (a:=a) (b:=b) swap ua' ub'
  obtain ⟨U,T,pair',left,right⟩ := swap.act.jointPrefix s.P.H s.trees s.zero s.allocation
    F.ki F.ij F.ka ad F.left F.right
  exact ⟨U,T,pair',
    F.fixPrefix sh pair'.left left (fun r m rk => old r m (s.trees.height.1 _ F.ka _ rk)),
    F.fixPrefix sh' pair'.right right (fun r m rk => old' r m (s.trees.height.1 _ F.ka _ rk)),
    (left.below _ ik _ _).mpr ab,(right.below _ ik _ _).mpr ab⟩

theorem Layout.lowerRepair (ad : IU4102.AD M.omega) (sh : Shape s w) (sh' : Shape s v)
    (same : ∀ q : N M, M.mem (rank s.P.I (lo q)) F.k → (TargetUsed w q ↔ TargetUsed v q))
    (ik : M.mem i F.k) (sib : Siblings M.omega s.P.a s.L s.W i a.v b.v)
    (ua : ¬ TargetUsed w (cp (rankIndex s.P i) a))
    (ub : ¬ TargetUsed w (cp (rankIndex s.P i) b)) :
    ∃ U T, F.Actions U T ∧ FixTargets s U w ∧ FixTargets s T v ∧
      IU4102.rel U i a.v b.v ∧ IU4102.rel T i a.v b.v := by
  have ia := s.trees.height.1 F.k F.ka _ ik
  have back (m : N M) : TargetUsed v (cp (rankIndex s.P i) m) →
      TargetUsed w (cp (rankIndex s.P i) m) :=
    (same _ (by rw [lo_cp,(rank_index_actual ia).1]; exact ik)).mpr
  exact F.lowerUnused ad sh sh' ik sib ua ub (fun h => ua (back _ h)) (fun h => ub (back _ h))

theorem Layout.upperRepair (sh : Shape s w) (v : N M) (ia : M.mem i s.P.a) (ji : M.mem F.j i)
    (sib : Siblings M.omega s.P.a s.L s.W i a.v b.v)
    (ua : ¬ TargetUsed w (cp (rankIndex s.P i) a))
    (ub : ¬ TargetUsed w (cp (rankIndex s.P i) b)) :
    ∃ U T, F.Actions U T ∧ FixTargets s U w ∧ FixTargets s T v ∧
      IU4102.rel U i a.v b.v ∧ Stationary T := by
  obtain ⟨U,swap⟩ := exchangeAction s.P.H s.trees ia a.ok b.ok sib
  obtain ⟨T,act,fixed⟩ := identityAction s.P.H M.omega s.P.a s.L s.W
  have oi := IU4103.ordMember s.trees.height ia
  have ii := oi.1 _ ji _ (IU4103.succMem F.ij)
  have ki := oi.1 _ ii _ (IU4103.succMem F.ki)
  have low : BankBelow U T F.k := by
    intro r rk m n
    have ri := oi.1 _ ki _ rk
    constructor
    · intro mn
      obtain ⟨y,my⟩ := act.defined (swap.act.types mn).1 (swap.act.types mn).2.1
      exact ((fixed _ _ _ my).symm.trans (swap.before _ _ _ ri mn)) ▸ my
    intro mn
    obtain ⟨y,my⟩ := swap.act.defined (act.types mn).1 (act.types mn).2.1
    exact ((swap.before _ _ _ ri my).symm.trans (fixed _ _ _ mn)) ▸ my
  have same (r : M.obj) (ri : M.mem r i) (part : M.obj → M.obj → Prop) :
      Respects r U U part := by
    intro m n x y mn xy
    rw [swap.before _ _ _ ri mn,swap.before _ _ _ ri xy]
  have joint (r : M.obj) (ri : M.mem r i) (part : M.obj → M.obj → Prop) :
      Respects r U T part := by
    intro m n x y mn xy
    rw [swap.before _ _ _ ri mn,fixed _ _ _ xy]
  have id' : Stationary T := fixed
  exact ⟨U,T,⟨swap.act,act,low,joint _ ki _,same _ ki _,id'.respects _ _,
    same _ ii _,id'.respects _ _,joint _ ii _,same _ ii _,id'.respects _ _,
    same _ ji _,id'.respects _ _⟩,exchangeFixes sh swap ua ub,fixesOfIdentity act fixed v,
    exchangeMoves swap ia,id'⟩

#print axioms exchangeFixes
#print axioms Layout.lowerUnused
#print axioms Layout.lowerRepair
#print axioms Layout.upperRepair
end IU4102Physical
