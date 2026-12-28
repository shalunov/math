import IU4102InsertMiddleSwap
import IU4102SplitCompatible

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

variable {g : Start s} {l' n' : N M} {h : Batch M}

def CommonBits (F : Layout s) (w : N M) (Y₀ Y : M.obj) (n l : N M) :=
  ∀ x, Mark s w F.k x → Incident F.c₀ x.v →
    (LinkBit Y₀ F.i n.v x.v ↔ LinkBit Y F.i l.v x.v)

def UpperBits (F : Layout s) (w : N M) (Y₀ Y : M.obj) (n l : N M) :=
  ∀ x, Mark s w F.j x → M.mem F.j s.P.a →
    (LinkBit Y₀ F.j x.v n.v ↔ LinkBit Y F.j x.v l.v)

theorem middleLink (pr : IU4102.succ k i) :
    RawTest Y i x y z₀ ↔ LinkBit Y i x y := by
  constructor
  · rintro ⟨f,a,g,h,⟨base,_⟩|⟨_,bit⟩⟩
    · exact (base.elim (fun z => z _ (IU4103.succMem pr)) (fun li => li.2 ⟨_,pr⟩)).elim
    exact ⟨_,⟨_,g,h⟩,bit⟩
  rintro ⟨a,⟨f,g,h⟩,bit⟩
  exact ⟨_,_,g,h,.inr ⟨⟨_,pr⟩,bit⟩⟩

theorem middleMark {p q : N M} (sh : Shape s w) (pq : Meets w p q)
    (e : rank s.P.I (lo p) = i) : Mark s w i (hi q) := by
  unfold Mark
  rw [← e,rank_index_read (sh.2.2 _ _ pq),show lo p = lo q from sh.1.2.1 _ _ pq,
    IU4101DenseMixed.pair_split]
  exact ⟨p,pq⟩

theorem middleMoveBit {x' y' : M.obj} (mv : Move s R D Y₀) (ki : IU4102.succ k i)
    (ij : IU4102.rel R i x x') (kl : IU4102.rel R k y y') :
    RawTest D i x y z₀ ↔ LinkBit Y₀ i x' y' :=
  (middleLink ki).trans (mv.link s.P.H ki ij kl)

theorem markedLink (stage : Stage s.P s.L s.W D Y n₀ w)
    (mv : Move s R D Y₀) (old : Holds s R w)
    (ia : M.mem i s.P.a) (ki : IU4102.succ k i)
    (mi : Mark s w i n) (mk : Mark s w k l) :
    LinkBit Y₀ i n.v l.v ↔ LinkBit Y i n.v l.v := by
  obtain ⟨p,pm⟩ := mi
  obtain ⟨q,ql⟩ := mk
  have ka := s.trees.height.1 _ ia _ (IU4103.succMem ki)
  have pi : rank s.P.I (lo p) = i := by
    rw [show lo p = _ from stage.1.1.2.1 _ _ pm,lo_cp,(rank_index_actual ia).1]
  have qk : rank s.P.I (lo q) = k := by
    rw [show lo q = _ from stage.1.1.2.1 _ _ ql,lo_cp,(rank_index_actual ka).1]
  have edge := stage.2.edges _ _ _ _ ql pm (by rw [pi,qk]; exact ki)
  have a := splitHold stage.1 old pm pi
  have b := splitHold stage.1 old ql qk
  rw [pi,hi_cp,hi_cp] at edge
  rw [hi_cp] at a b
  exact (middleMoveBit mv ki a b).symm.trans (edge.trans (middleLink ki))

theorem CommonBits.partner {F : Layout s}
    (bits : CommonBits F w Y₀ Y n l) (book : F.Booked w v)
    (orig : F.Typed Y₀ Y₁) (target : F.Typed Y Z)
    (src : MemberPair F.p₀ F.p₁ F.q₀ F.q₁ n.v n'.v)
    (dst : MemberPair F.p₀ F.p₁ F.q₀ F.q₁ l.v l'.v) :
    CommonBits F.turn v Y₁ Z n' l' := by
  rintro x mk ⟨q,qx⟩
  obtain ⟨y,qy⟩ := IU4103.total F.left.common.labels (IU4103.typed F.right.common.labels qx).1
  let a : N M := ⟨y,(IU4103.typed F.left.common.labels qy).2⟩
  have sh : SharedIndex F.c₀ F.c₁ a.v x.v := ⟨q,qy,qx⟩
  exact (orig.2.2.2.2.1 _ _ _ _ src sh).symm.trans
    ((bits a ((book.shared _ _ sh).mpr mk) ⟨_,qy⟩).trans (target.2.2.2.2.1 _ _ _ _ dst sh))

#print axioms middleMoveBit
#print axioms markedLink
#print axioms CommonBits.partner

end IU4102Physical
