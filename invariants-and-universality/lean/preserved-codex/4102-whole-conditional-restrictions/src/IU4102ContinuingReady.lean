import IU4102ContinuingBoth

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

variable {F : Layout s} {n₀ n₁ : N M}

theorem Synchronized.transfer (sync : Synchronized s k R T u₀ t)
    (one : Action s R) (two : Action s T)
    (su : Shape s u₀) (lt : M.mem (rank s.P.I (lo q)) k)
    (used : TargetUsed u₀ q) : TargetUsed t q := by
  obtain ⟨p,hp⟩ := used
  have ar := targetRead su hp
  obtain ⟨x,px⟩ := one.defined (active_mem ar) (hi p).ok
  obtain ⟨b,bx⟩ := two.ontoAt (active_mem ar) (one.types px).2.2
  let n : N M := ⟨b,(two.types bx).2.1⟩
  have iff' := sync _ (hi p) n (hi q) x lt px bx
  have left : cp (lo q) (hi p) = p :=
    (congrArg (fun r => cp r (hi p)) (su.1.2.1 _ _ hp).symm).trans (IU4101DenseMixed.pair_split p)
  rw [rank_index_read ar,left,IU4101DenseMixed.pair_split] at iff'
  exact ⟨_,iff'.mp hp⟩

theorem Layout.Outer.keepMark (outer : F.Outer w u₀)
    (pre : Pre w u₀) (su : Shape s u₀) (ik : i = F.k ∨ i = F.i)
    (ia : M.mem i s.P.a) (n : N M) : Mark s u₀ i n ↔ Mark s w i n := by
  refine ⟨?_,use_mono pre⟩
  rintro ⟨p,hp⟩
  rcases outer _ _ hp with old|outside
  · exact ⟨_,old⟩
  rw [show lo p = _ from su.1.2.1 _ _ hp,lo_cp,(rank_index_actual ia).1] at outside
  have oj := IU4103.succOrd (IU4103.succOrd (IU4103.ordMember s.trees.height F.ka) F.ki) F.ij
  have ki := IU4103.succMem F.ki
  have ij := IU4103.succMem F.ij
  have kj := oj.1 _ ij _ ki
  rcases ik with rfl|rfl
  · exact (outside.elim (IU4101.irref s.P.H _) (IU4103.asymm s.P.H kj)).elim
  exact (outside.elim (IU4103.asymm s.P.H ki) (IU4103.asymm s.P.H ij)).elim

theorem Layout.Booked.continueBoth (book : F.Booked w v)
    (one : Action s R) (two : Action s T) (su : Shape s u₀) (st : Shape s t)
    (wu : Pre w u₀) (vt : Pre v t) (new : F.Outer w u₀) (new' : F.Outer v t)
    (sync : Synchronized s F.k R T u₀ t) : F.Booked u₀ t := by
  refine ⟨fun _ lt => ⟨sync.transfer one two su lt,sync.turn.transfer two one st lt⟩,?_,?_⟩
  · intro m n mn
    rw [new.keepMark wu su (.inl rfl) F.ka,new'.keepMark vt st (.inl rfl) F.ka]
    exact book.shared _ _ mn
  intro ia a b ab
  have left : Touched s u₀ F.i F.p₀ a ↔ Touched s w F.i F.p₀ a :=
    exists_congr (fun _ => and_congr (new.keepMark wu su (.inr rfl) ia _) Iff.rfl)
  have right : Touched s t F.i F.p₁ b ↔ Touched s v F.i F.p₁ b :=
    exists_congr (fun _ => and_congr (new'.keepMark vt st (.inr rfl) ia _) Iff.rfl)
  exact left.trans ((book.classes ia a b ab).trans right.symm)

theorem Start.continueReady (g : Start s) (ad : IU4102.AD M.omega)
    (pair : g.Paired R T) (old : Holds s R w) (old' : Holds s T v)
    (sh : Shape s w) (sv : Shape s v) (book : g.layout.Booked w v)
    (su : Stage s.P s.L s.W g.D₀ Y n₀ u₀) (st : Stage s.P s.L s.W g.D₁ Z n₁ t)
    (wu : Pre w u₀) (vt : Pre v t) (new : g.layout.Outer w u₀) (new' : g.layout.Outer v t)
    (sync : Synchronized s g.layout.k R T u₀ t) : g.Ready Y Z n₀ n₁ u₀ t :=
  ⟨su,st,book.continueBoth pair.1 pair.2.1 su.1 st.1 wu vt new new' sync,
    g.continueBoth ad pair old old' sh sv book.below su.1 st.1 wu vt new new' sync⟩

#print axioms Synchronized.transfer
#print axioms Layout.Booked.continueBoth
#print axioms Start.continueReady
end IU4102Physical
