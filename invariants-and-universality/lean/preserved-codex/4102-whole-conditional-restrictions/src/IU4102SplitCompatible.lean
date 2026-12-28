import IU4102UpperDemand
import IU4102SplitBooked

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
open IU4102PreparedSplit IU4101CanonicalRawPoint IU4101Chart IU4101LookupPoolAlignment
variable {s : Setting M} {R T a b A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ : M.obj}
variable {θ F₀ t' u' v' h' S' J D p f B : M.obj}
variable {n₀ n₁ w₀ w₁ : N M}
variable {l' m' b₀ b₁ : N M}

private theorem succBit (pr : IU4102.succ k i) :
    RawTest Y i x y z₀ ↔ LinkBit Y i x y := by
  constructor
  · rintro ⟨f,a,g,h,⟨z|li,_⟩|⟨_,b⟩⟩
    · exact (z _ (IU4103.succMem pr)).elim
    · exact (li.2 ⟨_,pr⟩).elim
    exact ⟨_,⟨_,g,h⟩,b⟩
  rintro ⟨a,⟨f,g,h⟩,b⟩
  exact ⟨_,_,g,h,.inr ⟨⟨_,pr⟩,b⟩⟩

theorem splitHold (sh : Shape s w) (old : Holds s R w) {p q : N M}
    (pq : Meets w p q) (e : rank s.P.I (lo p) = i) :
    IU4102.rel R i (hi p).v (hi q).v := by
  subst i
  have ar := sh.2.2 _ _ pq
  exact old _ _ pq _ (active_mem ar) ar

variable (h : Batch M) (F : Layout s)

theorem Layout.sharedUpper (base : F.Based h d₀ d₁ R T Y₀ Y₁) (ty : F.Typed Y Z)
    (sh : Shape s w) (sv : Shape s v) (hw : Holds s R w) (hv : Holds s T v)
    (hit : SharedIndex F.c₀ F.c₁ l.v l'.v) :
    UpperDemand s d₀ d₁ F.k F.i (shared (bookOf s h) d₀ d₁ F.k) w v Y Z l l' := by
  have common := hit
  obtain ⟨r,rl,rl'⟩ := common
  constructor
  · intro a b c d ab cd ea ec eq
    rw [succBit F.ki,succBit F.ki]
    exact ty.2.2.1 _ _ _ ((base.classes.exactLeft _ _ _
      _ (splitHold sh hw ab ea) (splitHold sh hw cd ec)).mpr eq) ⟨r,rl,rl⟩
  · intro a b c d ab cd ea ec eq
    rw [succBit F.ki,succBit F.ki]
    rw [shared_flip _ d₀ d₁] at eq
    exact ty.2.2.2.1 _ _ _ ((base.classes.exactRight _ _ _
      _ (splitHold sv hv ab ea) (splitHold sv hv cd ec)).mpr eq) ⟨r,rl',rl'⟩
  intro a b c d ab cd ea ec eq
  rw [succBit F.ki,succBit F.ki]
  exact ty.2.2.2.2.1 _ _ _ _ ((base.classes.exactCross _ _ _
    _ (splitHold sh hw ab ea) (splitHold sv hv cd ec)).mpr eq) hit

theorem Layout.privateUpper (act : Actual s h D₀) (hd : M.mem d₀ s.P.X)
    (sh : Shape s w) (Y : M.obj) (l : N M) :
    UpperDemand s d₀ d₀ F.k F.i (alphabet (bookOf s h) d₀ F.k) w w Y Y l l := by
  suffices Compatible s (alphabet (bookOf s h) d₀ F.k) d₀ d₀ F.k F.i w w Y Y l l from
    ⟨this,this,this⟩
  intro a b c d ab cd ea ec eq
  have ar := sh.2.2 _ _ ab
  have cr := sh.2.2 _ _ cd
  have same : lo a = lo c := by
    rw [← rank_index_read ar,ea,← ec,rank_index_read cr]
  have num := (whole_unique s h act hd (ea ▸ active_mem ar) F.ki).mp eq
  have ac : a = c := (IU4101DenseMixed.pair_split a).symm.trans (by
    rw [same,num,IU4101DenseMixed.pair_split])
  rw [(sh.1.1 _ _ _ _ ab cd).mp ac]

#print axioms Layout.sharedUpper
#print axioms Layout.privateUpper
end IU4102Physical
