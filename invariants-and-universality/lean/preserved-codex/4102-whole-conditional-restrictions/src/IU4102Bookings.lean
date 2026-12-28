import IU4102OriginalOrbit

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
variable {s : Setting M} {R T : M.obj} {w₀ w₁ n₀ n₁ : N M}
variable (F : Layout s) (g : Start s)

abbrev Mark (s : Setting M) (w : N M) (i : M.obj) (m : N M) :=
  TargetUsed w (cp (rankIndex s.P i) m)

def Touched (s : Setting M) (w : N M) (i p b : M.obj) :=
  ∃ m : N M, Mark s w i m ∧ IU4102.val p m.v b

structure Layout.Booked (w v : N M) : Prop where
  below : ∀ q : N M, M.mem (rank s.P.I (lo q)) F.k → (TargetUsed w q ↔ TargetUsed v q)
  shared : ∀ m n : N M, SharedIndex F.c₀ F.c₁ m.v n.v → (Mark s w F.k m ↔ Mark s v F.k n)
  classes : M.mem F.i s.P.a → ∀ a b, SharedIndex F.q₀ F.q₁ a b → (Touched s w F.i F.p₀ a ↔ Touched s v F.i F.p₁ b)

structure Start.Ready (Y Z : M.obj) (n₀ n₁ w v : N M) : Prop where
  left : Stage s.P s.L s.W g.D₀ Y n₀ w
  right : Stage s.P s.L s.W g.D₁ Z n₁ v
  booked : g.layout.Booked w v
  done : g.Done w v

theorem sharedCode (p q : M.obj) {a b : Γ → M.obj} (da : V A a) (db : V A b) :
    D A (fun t => SharedIndex p q (a t) (b t)) := by
  apply D.ex
  exact (val_code' (V.const _) (V.last A) da.up).and (val_code' (V.const _) (V.last A) db.up)

theorem markCode (s : Setting M) (i : M.obj) {w m : Γ → N M} (dw : Num A w) (dm : Num A m) :
    D A (fun t => Mark s (w t) i (m t)) :=
  target_used_code dw ((Num.const (rankIndex s.P i)).cp dm)

theorem touchedCode (s : Setting M) (i p : M.obj) {w : Γ → N M} {b : Γ → M.obj}
    (dw : Num A w) (db : V A b) :
    D A (fun t => Touched s (w t) i p (b t)) := by
  apply D.exN
  let m := Num.norm (V.last A)
  exact (markCode s i dw.up m).and (val_code' (V.const _) m.v db.up)

theorem Layout.bookedCode {w v : Γ → N M} (dw : Num A w) (dv : Num A v) :
    D A (fun t => F.Booked (w t) (v t)) := by
  have h (w v : N M) : F.Booked w v ↔
      (∀ q : N M, M.mem (rank s.P.I (lo q)) F.k → (TargetUsed w q ↔ TargetUsed v q)) ∧
      (∀ m n : N M, SharedIndex F.c₀ F.c₁ m.v n.v → (Mark s w F.k m ↔ Mark s v F.k n)) ∧
      (M.mem F.i s.P.a → ∀ a b, SharedIndex F.q₀ F.q₁ a b → (Touched s w F.i F.p₀ a ↔ Touched s v F.i F.p₁ b)) :=
    ⟨fun h => ⟨h.below,h.shared,h.classes⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  refine D.congr ?_ (fun t => (h (w t) (v t)).symm)
  apply D.and
  · apply D.allN
    let q := Num.norm (V.last A)
    exact ((rank_code (V.const s.P.I) q.lo).mem (V.const _)).imp
      ((target_used_code dw.up q).iff (target_used_code dv.up q))
  apply D.and
  · apply D.allN
    apply D.allN
    let m := (Num.norm (V.last A)).up
    let n := Num.norm (V.last A.up)
    exact (sharedCode F.c₀ F.c₁ m.v n.v).imp
      ((markCode s F.k dw.up.up m).iff (markCode s F.k dv.up.up n))
  apply D.imp ((V.const F.i).mem (V.const s.P.a))
  apply D.all
  apply D.all
  let a := (V.last A).up
  let b := V.last A.up
  exact (sharedCode F.q₀ F.q₁ a b).imp
    ((touchedCode s F.i F.p₀ dw.up.up a).iff (touchedCode s F.i F.p₁ dv.up.up b))

theorem Start.readyCode (Y Z : M.obj) (n₀ n₁ : N M) {w v : Γ → N M}
    (dw : Num A w) (dv : Num A v) :
    D A (fun t => g.Ready Y Z n₀ n₁ (w t) (v t)) :=
  ((stage_code s.P s.L s.W g.D₀ Y n₀ dw).and ((stage_code s.P s.L s.W g.D₁ Z n₁ dv).and
    ((g.layout.bookedCode dw dv).and (g.doneCode dw dv)))).congr fun _ =>
      ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.left,h.right,h.booked,h.done⟩⟩

#print axioms Start.readyCode
end IU4102Physical
