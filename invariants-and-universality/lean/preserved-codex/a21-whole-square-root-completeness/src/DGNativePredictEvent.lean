import DGNativePathDescent
namespace ToralAbC.Nested.Descent.Shift.Paired.Native
open Symbolic Branch History Variable Scheduled Graded Decoration
open Nested.DualGauge
open Nested.Variable
open Set MeasureTheory
noncomputable section
local instance : MeasurableSpace Letter := borel Letter
local instance : BorelSpace Letter := ⟨rfl⟩
variable (T : Trees) (e : Tolerances)
local notation "q" => widthAt T e

theorem recentered_cyclic_triple (w : List Letter) (Q : Nat) (hw : w.length=Q) (p : ℤ) :
    Paired.triple (shiftTo (cyclic w) p) (-p) w Q := by
  have h := Paired.cyclic_triple hw
  refine ⟨?_,?_,?_⟩
  · have h' := occurs_shift (p:=p) h.1
    rwa [show (0:ℤ)-Q-p=-p-Q by omega] at h'
  · simpa using occurs_shift (p:=p) h.2.1
  · have h' := occurs_shift (p:=p) h.2.2
    rwa [show (0:ℤ)+Q-p=-p+Q by omega] at h'

theorem central_predictor_agrees_at (m H d : Nat) (hH : H=(m+1)+d)
    (hbirth : Variable.rank T m+1 ≤ Variable.rank T (m+1))
    (x y u : Tape Letter) (j k b : Row T H) (i : Fin (q H))
    (hpos : protectedInterval T e (m+1) (terminalCentral T e m) d
      (finCongr (congrArg (q) hH) i))
    (hy : reflectedPairAt T e H x y j k i)
    (hu : reflectedPairAt T e H x u j b i)
    (he : π T (hbirth.trans (rank_mono T (by omega : m+1≤H))) k =
        π T (hbirth.trans (rank_mono T (by omega : m+1≤H))) b) :
    y 0 = u 0 := by
  subst H
  exact protected_central_predictor_agreement T e m d hbirth x y u j k b i hpos hy hu he

theorem predictor_correct_on_protection (m n d : Nat) (hH : n+2=(m+1)+d)
    (hbirth : Variable.rank T m+1 ≤ Variable.rank T (m+1))
    (g : Branch.Vector) (x y : Tape Letter) (j k : Row T (n+2)) (i : Fin (q (n+2)))
    (hpos : protectedInterval T e (m+1) (terminalCentral T e m) d (finCongr (congrArg (q) hH) i))
    (h : reflectedPairAt T e (n+2) x y j k i)
    (he : π T (hbirth.trans (rank_mono T (by omega : m+1≤n+2))) k =
      move T (hbirth.trans (rank_mono T (by omega : m+1≤n+2))) g
        (π T (hbirth.trans (rank_mono T (by omega : m+1≤n+2))) j)) :
    reflectOriginPredictor T e (hbirth.trans (rank_mono T (by omega : m+1≤n+2))) g x = y 0 := by
  let ht := hbirth.trans (rank_mono T (by omega : m+1≤n+2))
  let b := canonicalProjectedRow T ht (π T ht k)
  let u := shiftTo (cyclic (twisted T e (n+2) b)) (i.rev.val:ℤ)
  have hFake : reflectedPairAt T e (n+2) x u j b i :=
    ⟨h.1,recentered_cyclic_triple _ _ (size_twisted T e _ _) _⟩
  have heq := (projected_canonical T ht (π T ht k)).symm
  have hr := central_predictor_agrees_at T e m (n+2) d hH hbirth x y u j k b i hpos h hFake heq
  have hR := (reflectedPairAt_decode T e n x y j k i h).1
  unfold reflectOriginPredictor
  rw [hR]
  have hl : (q (n+2):ℤ)-1-(i.val:ℤ) = i.rev.val := by
    have hi := i.isLt
    rw [Fin.val_rev]
    omega
  have hh : ((angleAt T e (n+2)).q:ℤ)-1+ -(i.val:ℤ) = i.rev.val := by
    rw [← hl]
    rfl
  change cyclic (twisted T e (n+2) (canonicalProjectedRow T ht (move T ht g (π T ht j))))
      ((angleAt T e (n+2)).q-1+ -(i.val:ℤ)) = _
  rw [← he,hh,hr]
  change cyclic (twisted T e (n+2) b) (i.rev.val:ℤ) =
    cyclic (twisted T e (n+2) b) (i.rev.val+0)
  rw [add_zero]

def finitePredictOk (n t : Nat) (ht : t ≤ Variable.rank T (n+2)) (g : Branch.Vector) :
    Set Paired.TapePair :=
  {p | ∃ (i : Fin (q (n+2))) (j : Row T (n+2)),
    centerAt T e n p.1 (-(i.val:ℤ),j) ∧
      p.2 0 = cyclic (twisted T e (n+2) (canonicalProjectedRow T ht (move T ht g (π T ht j))))
        ((angleAt T e (n+2)).q-1+ -(i.val:ℤ))}

theorem finitePredictOk_closed (n t : Nat) (ht : t ≤ Variable.rank T (n+2)) (g : Branch.Vector) :
    IsClosed (finitePredictOk T e n t ht g) := by
  unfold finitePredictOk
  apply Paired.some_closed
  intro i
  apply Paired.some_closed
  intro j
  exact ((centerAt_closed T e n (-(i.val:ℤ),j)).preimage continuous_fst).inter
    (isClosed_eq ((continuous_apply 0).comp continuous_snd) continuous_const)

theorem finitePredictOk_correct (n t : Nat) (ht : t ≤ Variable.rank T (n+2)) (g : Branch.Vector)
    (p : Paired.TapePair) (h : p ∈ finitePredictOk T e n t ht g) :
    reflectOriginPredictor T e ht g p.1 = p.2 0 := by
  obtain ⟨i,j,h₁,h₂⟩ := h
  unfold reflectOriginPredictor
  rw [(decodeCenter_some T e n p.1 _).mpr h₁]
  exact h₂.symm

theorem reflectedCenter_pairAt (n : Nat) (j k : Row T n) (i : Fin (q n)) :
    let p := reflectedCenter (twisted T e n j) (twisted T e n k) i.val
    reflectedPairAt T e n p.1 p.2 j k i := by
  let w := twisted T e n j
  let v := twisted T e n k
  have hw : w.length=q n := size_twisted T e n j
  have hv : v.length=q n := size_twisted T e n k
  have hr : (w.length:ℤ)-1-(i.val:ℤ) = i.rev.val := by
    rw [hw,Fin.val_rev]
    have hi := i.isLt
    omega
  refine ⟨recentered_cyclic_triple w _ hw _,?_⟩
  change Paired.triple (shiftTo (cyclic v) ((w.length:ℤ)-1-i.val)) _ _ _
  rw [hr]
  exact recentered_cyclic_triple v _ hv _

theorem finite_reflected_predictor_event (m n d D : Nat) (hH : n+2=(m+1)+d)
    (hbirth : Variable.rank T m+1 ≤ Variable.rank T (m+1))
    (g : Branch.Vector) (hp : parity g=1)
    (hg : ∀ l, n+2≤l → l<n+2+D → present T l (Variable.rank T m) g)
    (j k : Row T (n+2+D)) (i : Fin (q (n+2+D)))
    (hAct : π T (hbirth.trans (rank_mono T (by omega : m+1≤n+2+D))) k =
      move T (hbirth.trans (rank_mono T (by omega : m+1≤n+2+D))) g
        (π T (hbirth.trans (rank_mono T (by omega : m+1≤n+2+D))) j))
    (hGood : protectedInterval T e (n+2)
        (fun u => protectedInterval T e (m+1) (terminalCentral T e m) d
          (finCongr (congrArg (q) hH) u)) D i) :
    reflectedCenter (twisted T e (n+2+D) j) (twisted T e (n+2+D) k) i.val ∈
      finitePredictOk T e n (Variable.rank T m+1)
        (hbirth.trans (rank_mono T (by omega : m+1≤n+2))) g := by
  let p := reflectedCenter (twisted T e (n+2+D) j) (twisted T e (n+2+D) k) i.val
  let P := fun u : Fin (q (n+2)) => protectedInterval T e (m+1) (terminalCentral T e m) d
    (finCongr (congrArg (q) hH) u)
  let ht := hbirth.trans (rank_mono T (by omega : m+1≤n+2))
  have hpair := reflectedCenter_pairAt T e (n+2+D) j k i
  obtain ⟨j₀,k₀,i₀,hi₀,hpair₀,heq₀⟩ := reflected_interval_descent T e (n+2) D
    (Variable.rank T m) P ht g hp hg p.1 p.2 j k i hGood hpair hAct
  have hcorrect := predictor_correct_on_protection T e m n d hH hbirth g p.1 p.2 j₀ k₀ i₀ hi₀ hpair₀ heq₀
  have hdec := (reflectedPairAt_decode T e n p.1 p.2 j₀ k₀ i₀ hpair₀).1
  refine ⟨i₀,j₀,(decodeCenter_some T e n p.1 _).mp hdec,?_⟩
  unfold reflectOriginPredictor at hcorrect
  rw [hdec] at hcorrect
  exact hcorrect.symm
end
end ToralAbC.Nested.Descent.Shift.Paired.Native
