import IU4102Turn
import IU4102RowRepairInsert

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
variable {w' v' : N M}
variable (F : Layout s)

/-- Possible targets on the other side of the initial matching. -/
def Layout.Counterpart (q t : N M) :=
  lo q = lo t ∧
    ((M.mem (rank s.P.I (lo q)) F.k ∧ hi q = hi t) ∨
      (rank s.P.I (lo q) = F.k ∧ SharedIndex F.c₀ F.c₁ (hi q).v (hi t).v) ∨
      (rank s.P.I (lo q) = F.i ∧ MemberPair F.p₀ F.p₁ F.q₀ F.q₁ (hi q).v (hi t).v))

/-- Each added target comes from a target in the opposite original word. -/
def Layout.Origin (w v w' : N M) :=
  ∀ q, TargetUsed w' q → TargetUsed w q ∨ ∃ t, TargetUsed v t ∧ F.Counterpart q t

/-- Each eligible target on the right has some representative on the left. -/
def Layout.Serves (w v : N M) :=
  ∀ t, TargetUsed v t → (∃ q, F.Counterpart q t) → ∃ q, TargetUsed w q ∧ F.Counterpart q t

theorem Layout.counterTurn (link : F.Counterpart q t) : F.turn.Counterpart t q := by
  refine ⟨link.1.symm,?_⟩
  rw [← link.1]
  rcases link.2 with ⟨lo,eq⟩|⟨eq,sh⟩|⟨eq,mp⟩
  · exact .inl ⟨lo,eq.symm⟩
  · exact .inr (.inl ⟨eq,sharedTurn sh⟩)
  exact .inr (.inr ⟨eq,memberTurn mp⟩)

theorem Layout.counterSiblings (link : F.Counterpart q t) :
    Siblings M.omega s.P.a s.L s.W (rank s.P.I (lo q)) (hi q).v (hi t).v := by
  rcases link.2 with ⟨_,eq⟩|⟨eq,sh⟩|⟨eq,mp⟩
  · rw [eq]
    exact Siblings.refl
  · rw [eq]
    exact sh.sameParent F.left.common F.right.common
  rw [eq]
  exact mp.sameParent F.left.classes F.right.classes F.left.sharedClasses F.right.sharedClasses

theorem Layout.counterCode {q t : Γ → N M} (dq : Num A q) (dt : Num A t) :
    D A (fun x => F.Counterpart (q x) (t x)) := by
  let rank := rank_code (V.const s.P.I) dq.lo
  apply D.and (dq.lo.eq dt.lo)
  apply D.or ((rank.mem (V.const F.k)).and (dq.hi.eq dt.hi))
  apply D.or ((rank.eq (V.const F.k)).and (sharedCode _ _ dq.hi.v dt.hi.v))
  apply D.and (rank.eq (V.const F.i))
  apply D.ex
  apply D.ex
  let a := (V.last A).up
  let b := V.last A.up
  exact (val_code' (V.const F.p₀) dq.hi.v.up.up a).and
    ((val_code' (V.const F.p₁) dt.hi.v.up.up b).and (sharedCode _ _ a b))

theorem Layout.originCode (w v : N M) {w' : Γ → N M} (du : Num A w') :
    D A (fun x => F.Origin w v (w' x)) := by
  apply D.allN
  let q := Num.norm (V.last A)
  apply D.imp (target_used_code du.up q)
  apply D.or (target_used_code (Num.const w) q)
  apply D.exN
  let t := Num.norm (V.last A.up)
  exact (target_used_code (Num.const v) t).and (F.counterCode q.up t)

#print axioms Layout.originCode
#print axioms Layout.counterSiblings
#print axioms Layout.counterTurn
end IU4102Physical
