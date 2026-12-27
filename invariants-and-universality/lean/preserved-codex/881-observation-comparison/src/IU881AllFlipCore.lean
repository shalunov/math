import IU881TailSeries
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding

theorem jointFlipV (u : Num A i) (v : RV A y) : RV A (fun t => orbitFlip (i t) (y t)) :=
  rvChildTape v u (Num.cond ((v.bit.call u).eq (Num.const 0)) (Num.const 1) (Num.const 0))

def vectorTerm (n b k : N M) (x : Real M) :=
  squareChange M (realised d k b x) (realised d k b (orbitFlip n x))

theorem vector_code (n b : N M) : RailBank M (vectorTerm d n b) :=
  fun u v => square_change_V (digit_code d u (Num.const b) v)
    (digit_code d u (Num.const b) (orbitFlip_rv n v))

theorem vector_unit (n b k : N M) : UnitRail M (vectorTerm d n b k) :=
  (realised_unit d k b).change ⟨(realised_rails d k b).flip n,fun _ => next_bound d _ _ _⟩

theorem vector_sum_rails (n k : N M) : CutRails M (pathSum (changeVector d n) k) := by
  have h (b : N M) := path_sum_rails (vector_code d n b) (vector_unit d n b) k
  have e : pathSum (changeVector d n) k =
      fun x => CutAdd M (pathSum (vectorTerm d n 0) k x) (pathSum (vectorTerm d n 1) k x) := by
    funext x
    have g (b) := path_row (vector_code d n b) (vector_unit d n b) x
    have a (b) := accSum (g b).1 (g b).2
    have r := distance_bank d x (orbitFlip n x)
    exact accEq (accSum r.1 r.2) (accAdd (a 0) (a 1)) (fun _ => rfl) k
  rw [e]
  exact (h 0).add (h 1)

def badChange (n : N M) (x : Real M) := rowOverflow (tapeDistance d x (orbitFlip n x))

theorem bad_change_code : tapeSequence M (badChange d) :=
  fun u v => overflowD d v (jointFlipV u v)

theorem bad_change_borel (n : N M) : BTest M (badChange d n) := by
  have c : RailBank M (pathSum (changeVector d n)) := pathSumV (change_code d n)
  have t : tapeSequence M (fun i x => ∃ k, cutHas (pathSum (changeVector d n) k x) (qRead M i.v)) := by
    intro Γ A i y u v
    apply D.exN
    exact (qReadV u.v).up.mem (c (Num.norm (V.last A)) v.up)
  apply test_all t
  intro i
  exact test_ex (J:=fun k x => cutHas (pathSum (changeVector d n) k x) (qRead M i.v))
    (fun k v => (V.const _).mem (c k v)) (fun k => (vector_sum_rails d n k).has _)

theorem avoids_full {J : Real M → Prop} (m : NativeFair M μ) (c : BTest M J)
    (p : fullEvent M μ E) (h : ∀ x : Real M, M.mem x.v E → ¬ J x) : zeroEvent M μ J := by
  refine ⟨c.borel,?_⟩
  have e : TapeMeet M (tapeSet M J) E = M.empty := by
    apply eqSub _ (subNil _)
    intro t a
    obtain ⟨l,r⟩ := (tapeMeet_spec _ _ _).mp a
    obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp p.1).1 _ r)
    exact (h x r ((tapeSet_real c.code _).mp l)).elim
  rw [conull_meet m c.borel p.1 p.2,e,m.1.2.1]

theorem bad_change_zero (ad : AD M) (n : N M) : zeroEvent M d.μ (badChange d n) :=
  avoids_full d.m (bad_change_borel d n) (bilateral_full d ad n) (fun x h =>
    (row_bounded (distance_bank d x (orbitFlip n x))).mpr (comparison_series d ad n x h))

def allFlipNames :=
  ClopenDiff M (IU882.C M) (tapeSet M (fun x => ∃ n, badChange d n x))

theorem all_flip_full (ad : AD M) : fullEvent M d.μ (allFlipNames d) :=
  full_not_zero d.m (null_ex d.m (bad_change_code d) (bad_change_zero d ad))

theorem all_flip_series (x : Real M) (u : M.mem x.v (allFlipNames d)) (n : N M) :
    CutSummable M (tapeDistance d x (orbitFlip n x)) := by
  apply (row_bounded (distance_bank d x (orbitFlip n x))).mp
  exact fun e => ((clopenDiff_spec _ _ _).mp u).2
    ((tapeSet_real (tape_ex (bad_change_code d)) _).mpr ⟨n,e⟩)

end IU881.Freeze
