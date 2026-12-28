import IU4102ContinuingState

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
open IU4101LimitActualPath IU4101FrozenAncestors IU4101ClosedPathFreeze IU4101ContinuationDenseLean
open IU4101PhysicalFreeze IU4101TwoSortStage IU4101LimitLocation
open IU4101OrderedTemporaryCompletion IU4101ActualAddressDepth IU4101ConeSupport
variable {s : Setting M} {g : Start s} {R T : M.obj}
variable {u₀ u₁ w₀ w₁ p q b m' : N M}

theorem shapeBySubset (whole : Shape s u₀) (sub : WordSubset w u₀)
    (closed : TargetClosed s.P s.L s.W w) : Shape s w :=
  ⟨⟨fun _ _ _ _ a b => whole.1.1 _ _ _ _ (sub _ _ a) (sub _ _ b),
    fun _ _ a => whole.1.2.1 _ _ (sub _ _ a),
    fun _ _ _ _ a b => whole.1.2.2 _ _ _ _ (sub _ _ a) (sub _ _ b)⟩,
    closed,fun _ _ a => whole.2.2 _ _ (sub _ _ a)⟩

theorem shapeByStep (whole : Shape s u₀) (old : Shape s w)
    (sub : WordSubset w u₀) (next : Meets u₀ p q) (present : WordSubset b w)
    (closed : TargetClosed s.P s.L s.W (appendPair b p q)) :
    Shape s (appendPair w p q) := by
  apply shapeBySubset whole (sub.add next)
  intro x y xy i ia ip z za n h l ah zh desc
  rcases (meets_append _ _ _ _ _).mp xy with prev|⟨rfl,rfl⟩
  · exact use_mono (append_pre _ _ _) (old.2.1 x y prev i ia ip z za n h l ah zh desc)
  have small : WordSubset (appendPair b x y) (appendPair w x y) :=
    (present.trans (WordSubset.ofPre (append_pre _ _ _))).add
      ((meets_append _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩))
  exact small.used (closed x y ((meets_append _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩))
    i ia ip z za n h l ah zh desc)

theorem appendTarget (w p q b : N M) :
    TargetUsed (appendPair w p q) b ↔ TargetUsed w b ∨ b = q := by
  constructor
  · rintro ⟨x,h⟩
    rcases (meets_append _ _ _ _ _).mp h with old|⟨_,eq⟩
    · exact .inl ⟨_,old⟩
    exact .inr eq
  rintro (old|rfl)
  · exact use_mono (append_pre _ _ _) old
  exact ⟨_,(meets_append _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)⟩

theorem SameLower.both (same : SameLower s k w v) (p b q : N M) :
    SameLower s k (appendPair w p q) (appendPair v b q) := by
  intro x lt
  rw [appendTarget,appendTarget,same x lt]

theorem SameLower.upper {F : Layout s} (same : SameLower s F.k w v)
    (ar : active s.P r) (jr : M.mem F.j (rank s.P.I r)) (m l : N M) :
    SameLower s F.k (appendPair w (cp r m) (cp r l)) v := by
  intro x lt
  rw [appendTarget,same x lt]
  apply or_iff_left
  intro eq
  rw [eq,lo_cp] at lt
  have o := IU4103.ordMember s.trees.height (active_mem ar)
  have kr := o.1 _ (o.1 _ jr _ (IU4103.succMem F.ij)) _ (IU4103.succMem F.ki)
  exact IU4101.irref s.P.H _ (o.1 _ kr _ lt)

theorem sameLowerShape (ka : M.mem k s.P.a) (rk : M.mem (rank s.P.I r) k)
    (st : Shape s t) (sv : Shape s v) (vt : WordSubset v t)
    (pair : Meets t (cp r m') (cp r l))
    (sh : Shape s (appendPair w (cp r m) (cp r l)))
    (same : SameLower s k w v) : Shape s (appendPair v (cp r m') (cp r l)) := by
  apply shapeBySubset st (vt.add pair)
  intro p q hit i ia ip z za n h a ah zh desc
  rcases (meets_append _ _ _ _ _).mp hit with old|⟨rfl,rfl⟩
  · exact use_mono (append_pre _ _ _) (sv.2.1 _ _ old i ia ip z za n h a ah zh desc)
  rw [lo_cp] at ip
  have lt : M.mem (rank s.P.I h) k := by
    obtain ⟨d,di,nd,_⟩ := desc
    have ik : M.mem i k := (active_read (P:=s.P) ip).1 ▸ rk
    rcases nd with eq|less
    · subst d
      exact (ladderRankUnique s.trees.ladders di zh) ▸ ik
    exact (IU4103.ordMember s.trees.height ka).1 _ ik _ (ladderStrict s.trees.ladders di zh less)
  have old := sh.2.1 (cp r m) (cp r l)
    ((meets_append _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)) i ia (by rwa [lo_cp]) z za n h a ah zh desc
  exact ((same.both (cp r m) (cp r m') (cp r l)) _ (by rw [lo_cp]; exact lt)).mp old

#print axioms shapeByStep
#print axioms SameLower.upper
#print axioms sameLowerShape
end IU4102Physical
