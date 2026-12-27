import IU881PosteriorPath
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

theorem missesD (n : N M) (u : Num A i) (s : V A f) (v : RV A y) :
    D A (fun t => missesOften d n (i t) (qRead M (f t)) (y t)) := by
  apply D.and (v.v.mem (indexClassV d n u))
  apply D.and ((qReadV s).mem (V.const _))
  apply D.allN
  apply D.exN
  have j := Num.norm (V.last A.up)
  exact ((Num.norm (V.last A)).up.le j).and
    ((qReadV s.up.up).mem (flipPosteriorV d n (cylD v.up.up j) u.up.up
      (observationV _ _ v.up.up))).neg

def flipExceptions (n : N M) (x : Real M) :=
  ∃ j i : N M, missesOften d n j (qRead M i.v) x

theorem exceptions_code (n : N M) : Region M (flipExceptions d n) := by
  intro Γ A y v
  apply D.exN
  apply D.exN
  exact missesD d n (Num.norm (V.last A)).up (Num.norm (V.last A.up)).v v.up.up

theorem exceptions_zero (ad : AD M) (n : N M) : zeroEvent M d.μ (flipExceptions d n) := by
  apply null_ex (F:=fun j x => ∃ i : N M, missesOften d n j (qRead M i.v) x) d.m
  · intro Γ A i y u v
    apply D.exN
    exact missesD d n u.up (Num.norm (V.last A)).v v.up
  intro j
  exact null_ex (F:=fun i : N M => missesOften d n j (qRead M i.v)) d.m
    (fun i v => missesD d n (Num.const j) i.v v) (fun i => misses_null d ad n j _)

theorem posterior_along_hit (n j : N M) (x : Real M) (h : ¬ flipExceptions d n x)
    (w : flipIndex d n x = j) (q : QPos M) (t : cutHas (CutOne M) q) :
    ∃ l : N M, ∀ k, l ≤ k → cutHas (posteriorPath d n j k x) q := by
  apply Classical.byContradiction
  intro p
  apply h
  refine ⟨j,cp q.num q.den,?_⟩
  change missesOften d n j (qRead M (qCode q)) x
  rw [qRead_code]
  refine ⟨(index_mem d n j x).mpr w,t,fun l => ?_⟩
  exact Classical.byContradiction fun c => p ⟨l,fun k u =>
    Classical.byContradiction fun a => c ⟨k,u,a⟩⟩

theorem posterior_less_pair (ad : AD M) (n a : N M) (z : Real M) {j i : N M} (h : i < j) :
    M.sub (CutAdd M (flipPosterior d n a i z) (flipPosterior d n a j z)) (CutOne M) := by
  have s := posterior_row d ad n a z
  have b := accSum (t:=fun w => flipPosterior d n a w z) s.1 s.2
  have v := posterior_increasing d ad n a z (S i) j (Sle.mpr h)
  rw [sumBank_read,sumBank_read,posteriorRow,b.step,cutAdd_comm (b.value i) (b.term i)] at v
  have r := subChain (cut_add_increasing (b.term i) (b.value i)) v
  have p := cut_add_mono (b.term i) (b.term j) (b.value j) (b.term j) r (subId _)
  rw [← b.step] at p
  rw [← posterior_normalized d ad n a z]
  exact subChain p (fun _ g => (countableCutSum_has _ _).mpr ⟨S j,g⟩)

theorem posterior_pair_bound (ad : AD M) (n a : N M) (z : Real M) {j i : N M} (h : i ≠ j) :
    M.sub (CutAdd M (flipPosterior d n a i z) (flipPosterior d n a j z)) (CutOne M) := by
  rcases total i j with v|v
  · exact posterior_less_pair d ad n a z (v.resolve_left h)
  rw [cutAdd_comm ((posterior_unit d ad n a i).r.cut z) ((posterior_unit d ad n a j).r.cut z)]
  exact posterior_less_pair d ad n a z v

/-- A second summand under the same unit bound tends to zero as the
first tends to one. The convergence test uses internal rationals. -/
theorem other_vanish {s t : N M → M.obj} (a : ∀ i, M.mem (s i) (NumberCuts M))
    (b : ∀ i, M.mem (t i) (NumberCuts M)) (g : ∀ i, M.sub (CutAdd M (s i) (t i)) (CutOne M))
    (h : ∀ q, cutHas (CutOne M) q → ∃ l, ∀ k, l ≤ k → cutHas (s k) q) (r : QPos M) :
    ∃ l, ∀ k, l ≤ k → ¬ cutHas (t k) r := by
  apply Classical.byContradiction
  intro bad
  have u := cutOne_mem M
  have v := rationalCut_mem r
  apply cut_not_absorb_positive u (subId _) r
  intro x w
  have e := qCode_read (((numerical_cut_spec _).mp (cutAdd_mem u v)).1 _ w)
  rw [← e] at w ⊢
  rcases (cutAdd_has u v _).mp w with w|w|⟨p,q,i,j,y⟩
  · exact w
  · exact Classical.byContradiction (fun c => bad ⟨0,fun k _ z =>
      c (g k _ ((cutAdd_has (a k) (b k) _).mpr
        (.inr (.inl (rational_cut_below_positive (b k) z _ w)))))⟩)
  obtain ⟨l,f⟩ := h _ i
  exact Classical.byContradiction fun c => bad ⟨l,fun k p' z => c
    (g k _ ((cutAdd_has (a k) (b k) _).mpr (.inr (.inr ⟨p,q,f k p',
      rational_cut_below_positive (b k) z _ j,y⟩))))⟩

def indexIndicator (n j : N M) (x : Real M) :=
  if flipIndex d n x = j then CutOne M else M.empty

theorem posterior_converges (ad : AD M) (n : N M) (x : Real M) (h : ¬ flipExceptions d n x)
    (j : N M) :
    tendsToCut M (fun k => posteriorPath d n j k x) (indexIndicator d n j x) := by
  unfold indexIndicator
  split
  · rename_i w
    refine ⟨posterior_along_hit d n j x h w,fun q r l v => ⟨0,fun i _ g => ?_⟩⟩
    exact v (numerical_cut_down (cutOne_mem M) ((posterior_path_unit d ad n j i).b x _ g) l)
  rename_i w
  refine ⟨fun _ v => (M.empty_spec _ v).elim,fun _ r _ _ => ?_⟩
  exact other_vanish (s:=fun k => posteriorPath d n (flipIndex d n x) k x)
    (fun k => (posterior_path_unit d ad n _ k).r.cut x)
    (fun k => (posterior_path_unit d ad n j k).r.cut x)
    (fun k => posterior_pair_bound d ad n (Cyl x k) (observes d x) w)
    (posterior_along_hit d n _ x h rfl) r

end IU881.Freeze
