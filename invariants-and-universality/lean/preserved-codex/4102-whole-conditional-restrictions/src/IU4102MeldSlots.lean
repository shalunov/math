import IU4102Meld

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
set_option maxHeartbeats 35000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
open IU4101LimitActualPath IU4101FrozenAncestors IU4101ClosedPathFreeze IU4101ContinuationDenseLean
open IU4101PhysicalFreeze IU4101TwoSortStage IU4101LimitLocation
open IU4102PreparedSplit IU4101CanonicalRawPoint IU4101Chart IU4101LookupPoolAlignment
variable {s : Setting M} {R T a b A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ : M.obj}
variable {θ F₀ t' u' v' h' S' J D p f B : M.obj}
variable {n₀ n₁ : N M}

open IU4101ActualAddressDepth IU4101OrderedTemporaryCompletion IU4101ConeSupport
variable {u p₀ p₁ p' q q' m' l' : N M}

theorem meldPairEq {x y : N M} (same : lo x = lo y) (digit : (hi x).v = (hi y).v) :
    x = y := (IU4101DenseMixed.pair_split x).symm.trans (by
  rw [same,show hi x = hi y from N.ext digit,IU4101DenseMixed.pair_split])

theorem RelatedSlot.unique (ar : Action s R) (at' : Action s T)
    (a : RelatedSlot s k R T p₀ t) (b : RelatedSlot s k R T p₁ t) :
    p₀ = p₁ := by
  obtain ⟨x,px,tx⟩ := a.via
  obtain ⟨y,qy,ty⟩ := b.via
  have same := a.eq.trans b.eq.symm
  rw [at'.single ty tx,← same] at qy
  exact meldPairEq same (ar.distinct px qy)

theorem RelatedSlot.existsLeft (ka : M.mem k s.P.a) (ar : Action s R) (at' : Action s T)
    (lt : M.mem (rank s.P.I (lo t)) k) : ∃ p, RelatedSlot s k R T p t := by
  have ia := s.trees.height.1 _ ka _ lt
  obtain ⟨x,tx⟩ := at'.defined ia (hi t).ok
  obtain ⟨m,mx⟩ := ar.ontoAt ia (at'.types tx).2.2
  refine ⟨cp (lo t) ⟨m,(ar.types mx).2.1⟩,lo_cp _ _,?_,?_⟩
  · rwa [lo_cp]
  rw [lo_cp,hi_cp]
  exact ⟨_,mx,tx⟩

theorem RelatedSlot.parents (ar : Action s R) (at' : Action s T)
    (one : RelatedSlot s k R T p₀ p₁) (two : RelatedSlot s k R T q q') :
    Parent s.P.a s.L s.W s.P.I p₀ q ↔ Parent s.P.a s.L s.W s.P.I p₁ q' := by
  obtain ⟨x,px,p'x⟩ := one.via
  obtain ⟨y,qy,q'y⟩ := two.via
  have right := at'.parent _ _ _ _ _ _ p'x q'y
  have left := ar.parent _ _ _ _ _ _ px qy
  unfold Parent
  rw [one.eq,two.eq] at left ⊢
  exact left.trans right.symm

theorem Meld.copy (ka : M.mem k s.P.a) (ar : Action s R) (at' : Action s T)
    (meld : Meld s k R T w v u) (hit : Meets v t q)
    (lt : M.mem (rank s.P.I (lo t)) k) :
    ∃ p, Meets u p q ∧ RelatedSlot s k R T p t := by
  obtain ⟨p,rel⟩ := RelatedSlot.existsLeft ka ar at' lt
  exact ⟨p,(meld.spec _ _).mpr (.inr ⟨t,hit,rel⟩),rel⟩

theorem Meld.exchange (ar : Action s R) (at' : Action s T)
    (sw : Meld s k R T w v u) (sv : Meld s k T R v w t)
    (a : RelatedSlot s k R T p₀ p₁) (hit : Meets u p₀ q) : Meets t p₁ q := by
  apply (sv.spec _ _).mpr
  rcases (sw.spec _ _).mp hit with old|⟨p',h,b⟩
  · exact .inr ⟨_,old,a.rev⟩
  exact .inl (b.rev.unique at' ar a.rev ▸ h)

theorem meldSync (ka : M.mem k s.P.a) (ar : Action s R) (at' : Action s T)
    (sw : Meld s k R T w v u) (sv : Meld s k T R v w t) :
    Synchronized s k R T u t := by
  intro i m n l x ik mx nx
  have rel : RelatedSlot s k R T (cp (rankIndex s.P i) m) (cp (rankIndex s.P i) n) := by
    have ia := s.trees.height.1 _ ka _ ik
    refine ⟨by rw [lo_cp,lo_cp],?_,?_⟩
    · rwa [lo_cp,(rank_index_actual ia).1]
    rw [lo_cp,lo_cp,hi_cp,hi_cp,(rank_index_actual ia).1]
    exact ⟨_,mx,nx⟩
  exact ⟨sw.exchange ar at' sv rel,sv.exchange at' ar sw rel.rev⟩

#print axioms RelatedSlot.unique
#print axioms RelatedSlot.parents
#print axioms Meld.copy
#print axioms meldSync

end IU4102Physical
