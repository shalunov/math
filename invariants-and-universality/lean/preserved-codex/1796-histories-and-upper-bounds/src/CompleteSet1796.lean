import CompleteFormula1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G : GroupCode M) {Q R f d b σ : M.obj}

def ClosedRecord (M : ZFCModel.{0}) (ω Q z : M.obj) :=
  ∃ A m e i p σ d b, Components M z A m e i p ∧ p = M.ordered σ d ∧
    RowClosed M ω Q A b ∧
    ∀ x y r v h u, M.mem x A → M.mem y A → M.mem r Q →
      M.atPair i x v → Mult M m v y h → M.atPair d h u → (Test M b x y r ↔ M.mem r u)

theorem dClosedRecord (M : ZFCModel.{0}) (ω Q z : Nat) :
    M.D (fun s => ClosedRecord M (s ω) (s Q) (s z)) := by
  unfold ClosedRecord Components Test Mult
  repeat first | apply dClosed | apply D.orderedEq | apply D.atPair | apply D.atom |
    apply D.both | apply D.some | apply D.imp | apply D.every | apply D.iff

theorem closed_record (q : Fractions M Q) (n : CutNorm G Q R f d) :
    ClosedRecord M M.omega Q (recordAt G σ d) ↔ CutComplete G d := by
  constructor
  · rintro ⟨A,m,e,i,p,s,v,h,c,j,k,l⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tuple_inj (components_iff.mp c)
    obtain ⟨rfl,rfl⟩ := ordered_inj j
    refine ⟨h,fun x y hx hy r => ?_,(closed_rows G q).mp k⟩
    exact test_iff.symm.trans (l _ _ _ _ _ _ hx hy (q.has r) (G.unary.2 _ hx).2
      ((mult_iff G (inverse_mem G hx) hy).mpr rfl) (n.norm.2 _ (delta_mem G hx hy)).2)
  rintro ⟨h,v,k⟩
  refine ⟨_,_,_,_,_,σ,d,h,components_iff.mpr rfl,rfl,(closed_rows G q).mpr k,?_⟩
  intro x y r a z u hx hy hr j o l
  obtain ⟨t,rfl⟩ := (q _).mp hr
  obtain rfl := (show G.inverse x = a from map_at G.unary j)
  obtain rfl := (mult_iff G (inverse_mem G hx) hy).mp o
  rw [← map_at n.norm l]
  exact test_iff.trans (v _ _ hx hy t)

theorem closed_subset (M : ZFCModel.{0}) (Z Q : M.obj) :
    ∃ B, M.sub B Z ∧ ∀ z, M.mem z Z → (M.mem z B ↔ ClosedRecord M M.omega Q z) := by
  obtain ⟨B,l⟩ := M.cut Z (push M.omega (M.env Q))
    (fun s => ClosedRecord M (s 1) (s 2) (s 0)) (by apply dClosedRecord)
  exact ⟨B,fun _ h => ((l _).mp h).1,fun z hz => (l z).trans (and_iff_right hz)⟩

end IU1796.History
