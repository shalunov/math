import IU881SeriesComparison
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

def distancePath (n j : N M) := alongHistory d (digitDistance d n j)

theorem distance_path_code (n j : N M) : RailBank M (distancePath d n j) :=
  along_code d (J:=digitDistance d n j) (distanceV d n j)

theorem refined_path_unit (ad : AD M) (n j k : N M) (t : b = 0 ∨ b = 1) :
    UnitRail M (alongHistory d (fun a => refinedBit d n a j b) k) :=
  along_unit d (J:=fun a => refinedBit d n a j b)
    (fun i v => refinedBitV d n i (Num.const j) (Num.const b) v) k
    (fun _ h => refined_unit d ad n j h t)

theorem distance_path_rails (ad : AD M) (n j k : N M) :
    CutRails M (distancePath d n j k) := by
  have f (b) (t : b = 0 ∨ b = 1) := along_unit d
    (J:=fun a z => squareChange M (refinedBit d n a j b z) (nextCut d a b z))
    (fun i v => square_change_V (refinedBitV d n i (Num.const j) (Num.const _) v)
      (nextV d i (Num.const b) v)) k (fun _ h => distance_part d ad n j h t)
  exact (f 0 (.inl rfl)).r.add (f 1 (.inr rfl)).r

theorem distance_path_bound (ad : AD M) (n j k : N M) (x : Real M) :
    M.sub (distancePath d n j k x) (RationalCut M (qAdd (qOne M) (qOne M))) := by
  rw [← cut_add_rational]
  have h : Level k (Cyl x k) := ⟨x,rfl⟩
  have f := distance_part d ad n j h (Or.inl (rfl : (0 : N M) = 0))
  have g := distance_part d ad n j h (Or.inr (rfl : (1 : N M) = 1))
  exact cut_add_mono (f.r.cut (observes d x)) (g.r.cut (observes d x)) (cutOne_mem M) (cutOne_mem M)
    (f.b _) (g.b _)

theorem eventually_positive (ad : AD M) (n : N M) (x : Real M) (u : M.mem x.v (posteriorCore d n)) :
    ∃ q : QPos M, ∃ l, ∀ k, l ≤ k →
      M.sub (RationalCut M q) (posteriorPath d n (flipIndex d n x) k x) := by
  have w := (posterior_core_mem d ad n x u).2.2.2.1 (flipIndex d n x)
  rw [indexIndicator,ite_eq_left rfl] at w
  have e : ∃ t, M.mem t (CutOne M) := by
    apply Classical.byContradiction
    intro h
    exact rational_nonzero (qOne M) (eqSub (fun t v => (h ⟨t,v⟩).elim) (subNil _))
  obtain ⟨t,s⟩ := e
  have g : cutHas (CutOne M) (qRead M t) := by
    rwa [cutHas,qCode_read (((numerical_cut_spec _).mp (cutOne_mem M)).1 _ s)]
  obtain ⟨l,v⟩ := w.1 _ g
  exact ⟨_,l,fun k h => rational_cut_below_positive ((posterior_path_unit d ad n _ k).r.cut x) (v k h)⟩

theorem refinement_comparison (ad : AD M) (n : N M) (x : Real M) (u : M.mem x.v (posteriorCore d n)) :
    CutSummable M (fun k => distancePath d n (flipIndex d n x) k x) := by
  let j := flipIndex d n x
  obtain ⟨_,v,p,_,h⟩ := posterior_core_mem d ad n x u
  obtain ⟨q,l,s⟩ := eventually_positive d ad n x u
  have r := distance_path_rails d ad n j
  have w : wordTable M (NumberCuts M) (fun k => distancePath d n j k x) :=
    word_table (distance_path_code d n j (Num.norm (V.root M)) (RV.const x)) (fun k => (r k).cut x)
  apply eventual_sum_comparison w _ (fun k => distance_path_bound d ad n j k x) (h j) l (qMul q q)
  intro k t
  have b := rationalCut_mem q
  have y := (posterior_path_unit d ad n j k).r.cut x
  have c := s k t
  have g := subChain (mulRight b y b c) (cut_left_scale_mono y b y c)
  rw [cut_mul_rational] at g
  exact subChain (mulRight (rationalCut_mem _) (cutMul_mem y y) ((r k).cut x) g)
    (bayes_distance_bound d ad n j (k:=k) ⟨x,rfl⟩ v (p k))

end IU881.Freeze
