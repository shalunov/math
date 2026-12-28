import IU4102RowRepair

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

variable (F : Layout s)

theorem Layout.rankCases (ia : M.mem i s.P.a) :
    M.mem i F.k ∨ (i = F.k ∨ i = F.i ∨ i = F.j) ∨ M.mem F.j i := by
  have oj := IU4103.succOrd (IU4103.succOrd (IU4103.ordMember s.trees.height F.ka) F.ki) F.ij
  rcases IU4103.compareOrd s.P.H (IU4103.ordMember s.trees.height ia) oj with (ij|eq)|ji
  · rcases (F.ij i).mp ij with ii|eq
    · rcases (F.ki i).mp ii with ik|eq
      · exact .inl ik
      exact .inr (.inl (.inl eq))
    exact .inr (.inl (.inr (.inl eq)))
  · exact .inr (.inl (.inr (.inr eq)))
  exact .inr (.inr ji)

/-- A patch of the three active rows fixes all old targets as soon as
the three supplied permutations fix the old targets on their own rows. -/
theorem Layout.fixActiveRows (sh : Shape s w) (act : Action s U)
    (low : FixedBelow F.k U)
    (rows : ActiveRows s.P.a s.L s.W F.k F.i F.j U f g h)
    (one : ∀ (m : N M) y, TargetUsed w (cp (rankIndex s.P F.k) m) →
      IU4102.val f m.v y → m.v = y)
    (two : ∀ (m : N M) y, TargetUsed w (cp (rankIndex s.P F.i) m) →
      IU4102.val g m.v y → m.v = y)
    (three : ∀ (m : N M) y, TargetUsed w (cp (rankIndex s.P F.j) m) →
      IU4102.val h m.v y → m.v = y) : FixTargets s U w := by
  apply fixTargetsOfClosed sh act
  intro r m y ra used my sib
  rcases F.rankCases ra with rk|(eq|eq|eq)|jr
  · exact low r _ _ rk my
  · subst r
    exact one m y used (rows.first _ _ my)
  · subst r
    exact two m y used (rows.second _ _ my)
  · subst r
    exact three m y used (rows.third _ _ my)
  exact fixedDigit s sib fun d => rows.above r _ _ d jr my

/-- The prefix patch preserves targets on every higher row once its
prescribed lower action fixes the targets below the split. -/
theorem Layout.fixPrefix (sh : Shape s w) (act : Action s U)
    (patch : PrefixPatch M.omega s.P.a s.L s.W F.k F.i F.j T U)
    (low : ∀ (i : M.obj) (m : N M), M.mem i F.k →
      TargetUsed w (cp (rankIndex s.P i) m) → IU4102.rel T i m.v m.v) :
    FixTargets s U w := by
  apply fixTargetsOfClosed sh act
  intro r m y ra used my sib
  rcases F.rankCases ra with rk|active|jr
  · exact act.single ((patch.below _ rk _ _).mpr (low _ m rk used)) my
  · apply (patch.fixed _ _ _ active my).mpr
    intro l x p
    have lk := s.trees.activeParentBelow s.P.H s.zero s.allocation F.ki F.ij ra active p
    exact (patch.below _ lk _ _).mp ((act.parentsStill s.P.H s.trees my).mp sib _ _ p)
  exact fixedDigit s sib fun d => patch.above r _ _ d jr my

#print axioms Layout.rankCases
#print axioms Layout.fixActiveRows
#print axioms Layout.fixPrefix
end IU4102Physical
