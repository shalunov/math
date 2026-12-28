import IU4102RowRepairInsert
import IU4102Turn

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

def Layout.Outer (F : Layout s) (w u : N M) : Prop :=
  ∀ p q, Meets u p q → Meets w p q ∨ M.mem (rank s.P.I (lo p)) F.k ∨
    M.mem F.j (rank s.P.I (lo p))

def Synchronized (s : Setting M) (k R T : M.obj) (u t : N M) : Prop :=
  ∀ (i : M.obj) (m m' l : N M) (x : M.obj), M.mem i k →
    IU4102.rel R i m.v x → IU4102.rel T i m'.v x →
    (Meets u (cp (rankIndex s.P i) m) (cp (rankIndex s.P i) l) ↔
     Meets t (cp (rankIndex s.P i) m') (cp (rankIndex s.P i) l))

def WordSubset (w v : N M) := ∀ p q, Meets w p q → Meets v p q

theorem WordSubset.refl (w : N M) : WordSubset w w := fun _ _ h => h

theorem WordSubset.trans (h : WordSubset w v) (j : WordSubset v t) :
    WordSubset w t := fun _ _ z => j _ _ (h _ _ z)

theorem WordSubset.ofPre (h : Pre w v) : WordSubset w v :=
  fun _ _ => meets_mono h

theorem WordSubset.used (h : WordSubset w v) (u : TargetUsed w q) : TargetUsed v q :=
  u.imp (fun _ => h _ _)

theorem WordSubset.add (h : WordSubset w v) (pq : Meets v p q) :
    WordSubset (appendPair w p q) v := by
  intro x y xy
  rcases (meets_append _ _ _ _ _).mp xy with z|⟨rfl,rfl⟩
  · exact h _ _ z
  exact pq

theorem Layout.Outer.mono {F : Layout s} (h : F.Outer w u₀) (wv : WordSubset w v) :
    F.Outer v u₀ := fun _ _ z => (h _ _ z).imp_left (wv _ _)

theorem Synchronized.turn (sync : Synchronized s k R T u₀ t) :
    Synchronized s k T R t u₀ := fun _ _ _ _ _ lt mx nx => (sync _ _ _ _ _ lt nx mx).symm

theorem Synchronized.original (sync : Synchronized s g.layout.k R T u₀ t)
    (pair : g.Paired R T) : Synchronized s g.layout.k g.A₀ g.A₁ u₀ t := by
  obtain ⟨_,_,_,_,banks,left,right⟩ := pair
  intro i m n l x ik mx nx
  obtain ⟨y,xy⟩ := banks.left.defined (s.trees.height.1 _ g.layout.ka _ ik)
    (g.left.per.types mx).2.2
  exact sync _ _ _ _ _ ik ((left _ _ _).mpr ⟨x,mx,xy⟩)
    ((right _ _ _).mpr ⟨x,nx,(banks.prefixBank _ ik _ _).mp xy⟩)

def SameLower (s : Setting M) (k : M.obj) (w v : N M) :=
  ∀ q : N M, M.mem (rank s.P.I (lo q)) k → (TargetUsed w q ↔ TargetUsed v q)

structure Continuation (g : Start s) (u t w v : N M) : Prop where
  left : Shape s w
  right : Shape s v
  same : SameLower s g.layout.k w v
  done : g.Done w v
  wu : WordSubset w u
  vt : WordSubset v t

theorem Continuation.turn (h : Continuation g u₀ t w v) :
    Continuation g.turn t u₀ v w := by
  obtain ⟨R,T,pa,x,y⟩ := h.done
  exact ⟨h.right,h.left,fun _ lt => (h.same _ lt).symm,⟨T,R,g.turnPaired pa,y,x⟩,h.vt,h.wu⟩

theorem wordSubsetCode {w v : Γ → N M} (dw : Num A w) (dv : Num A v) :
    D A (fun x => WordSubset (w x) (v x)) := by
  apply D.allN
  apply D.allN
  let p := (Num.norm (V.last A)).up
  let q := Num.norm (V.last A.up)
  exact (meets_code dw.up.up p q).imp (meets_code dv.up.up p q)

theorem sameLowerCode (s : Setting M) (k : M.obj) {w v : Γ → N M} (dw : Num A w) (dv : Num A v) :
    D A (fun x => SameLower s k (w x) (v x)) := by
  apply D.allN
  let q := Num.norm (V.last A)
  exact ((rank_code (V.const s.P.I) q.lo).mem (V.const k)).imp
    ((target_used_code dw.up q).iff (target_used_code dv.up q))

theorem continuationCode (g : Start s) (u t : N M) {w v : Γ → N M}
    (dw : Num A w) (dv : Num A v) : D A (fun x => Continuation g u t (w x) (v x)) :=
  ((closed_shape_code s.P s.L s.W dw).and ((closed_shape_code s.P s.L s.W dv).and
    ((sameLowerCode s g.layout.k dw dv).and ((g.doneCode dw dv).and
    ((wordSubsetCode dw (Num.const u)).and (wordSubsetCode dv (Num.const t))))))).congr fun _ =>
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩,
      fun h => ⟨h.left,h.right,h.same,h.done,h.wu,h.vt⟩⟩

#print axioms Synchronized.original
#print axioms Continuation.turn
#print axioms continuationCode
end IU4102Physical
