import IU4102Ordinary
import IU4102InsertMiddleStage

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

variable (F : Layout s) {l' m' : N M}

theorem afterMiddle {p : M.obj} (lp : IU4102.val p l.v b)
    (labels : IU4103.maps p M.omega M.omega) (ar : active s.P r)
    (atI : rank s.P.I r = i) (a : M.obj) :
    Touched s (appendPair w (cp r m) (cp r l)) i p a ↔ Touched s w i p a ∨ b = a := by
  have ri : rankIndex s.P i = r := by rw [← atI,rank_index_read ar]
  constructor
  · rintro ⟨n,⟨x,h⟩,na⟩
    rcases (meets_append _ _ _ _ _).mp h with old|⟨_,eq⟩
    · exact .inl ⟨n,⟨x,old⟩,na⟩
    cases (cp_inj eq).2
    exact .inr (IU4103.unique labels lp na)
  · rintro (⟨n,h,na⟩|rfl)
    · exact ⟨n,use_mono (append_pre _ _ _) h,na⟩
    refine ⟨l,⟨cp r m,?_⟩,lp⟩
    rw [ri]
    exact (meets_append _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)

theorem Layout.subMiddle (ar : active s.P r) (atI : rank s.P.I r = F.i) :
    (∀ q, M.mem (rank s.P.I (lo q)) F.k →
      (TargetUsed (appendPair w (cp r m) (cp r l)) q ↔ TargetUsed w q)) ∧
    ∀ n, Mark s (appendPair w (cp r m) (cp r l)) F.k n ↔ Mark s w F.k n := by
  have ki : M.mem F.k (rank s.P.I r) := atI.symm ▸ IU4103.succMem F.ki
  have o := IU4103.ordMember s.trees.height (active_mem ar)
  have ne {x : M.obj} (xr : M.mem x (rank s.P.I r)) : x ≠ rank s.P.I r :=
    fun eq => IU4101.irref s.P.H _ (eq ▸ xr)
  exact ⟨fun _ qk => sameOffRank s (ne (o.1 _ ki _ qk)),fun _ => markOffRank s F.ka (ne ki)⟩

theorem Layout.bookMiddleLeft (old : F.Booked w v)
    (ar : active s.P r) (atI : rank s.P.I r = F.i)
    (lp : IU4102.val F.p₀ l.v a)
    (single : Touched s w F.i F.p₀ a ∨ ¬ Incident F.q₀ a) :
    F.Booked (appendPair w (cp r m) (cp r l)) v := by
  obtain ⟨small,marks⟩ := F.subMiddle (w:=w) (m:=m) (l:=l) ar atI
  refine ⟨fun q qk => (small q qk).trans (old.below q qk),
    fun b c bc => (marks b).trans (old.shared _ _ bc),?_⟩
  intro ia x y xy
  rw [afterMiddle lp F.left.classes.labels ar atI,← old.classes ia x y xy]
  refine ⟨fun p => p.elim id (fun ax => ?_),Or.inl⟩
  subst x
  exact single.resolve_right (fun no => no ⟨_,xy.choose_spec.1⟩)

theorem Layout.bookMiddleBoth (old : F.Booked w v)
    (ar : active s.P r) (atI : rank s.P.I r = F.i)
    (pair : MemberPair F.p₀ F.p₁ F.q₀ F.q₁ l.v l'.v) :
    F.Booked (appendPair w (cp r m) (cp r l)) (appendPair v (cp r m') (cp r l')) := by
  obtain ⟨small,marks⟩ := F.subMiddle (w:=w) (m:=m) (l:=l) ar atI
  obtain ⟨small',marks'⟩ := F.subMiddle (w:=v) (m:=m') (l:=l') ar atI
  refine ⟨fun q qk => (small q qk).trans ((old.below q qk).trans (small' q qk).symm),
    fun b c bc => (marks b).trans ((old.shared _ _ bc).trans (marks' c).symm),?_⟩
  obtain ⟨a,b,la,lb,u,ua,ub⟩ := pair
  intro ia x y xy
  rw [afterMiddle la F.left.classes.labels ar atI,
    afterMiddle lb F.right.classes.labels ar atI,old.classes ia x y xy]
  obtain ⟨v,vx,vy⟩ := xy
  apply or_congr Iff.rfl
  constructor
  · rintro rfl
    cases F.left.sharedClasses.single _ _ _ ua vx
    exact IU4103.unique F.right.sharedClasses.labels ub vy
  · rintro rfl
    cases F.right.sharedClasses.single _ _ _ ub vy
    exact IU4103.unique F.left.sharedClasses.labels ua vx

#print axioms Layout.bookMiddleLeft
#print axioms Layout.bookMiddleBoth

end IU4102Physical
