import IU881BlockComparison
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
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
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

/-- The finite part of the very same nonnegative cut carrier used by NativeFair.
The bound is internal and need not be a standard rational. -/
structure NN (M : Model.{u}) where
  v : M.obj
  ok : M.mem v (NumberCuts M)
  bound : ∃ q : QPos M, M.sub v (RationalCut M q)

theorem NN.ext {s t : NN M} (e : s.v = t.v) : s = t := by
  cases s; cases t; congr

def rat (q : QPos M) : NN M := ⟨_,rationalCut_mem q, q,subId _⟩

instance nnZero : Zero (NN M) := ⟨⟨_,numerical_zero M,qOne M,subNil _⟩⟩
instance nnOne : One (NN M) := ⟨rat (qOne M)⟩
instance nnAdd : Add (NN M) where
  add s t := ⟨_,cutAdd_mem s.ok t.ok,by
    obtain ⟨q,u⟩ := s.bound
    obtain ⟨r,v⟩ := t.bound
    refine ⟨qAdd q r,?_⟩
    rw [← cut_add_rational]
    exact cut_add_mono s.ok t.ok (rationalCut_mem q) (rationalCut_mem r) u v⟩

instance nnMul : Mul (NN M) where
  mul s t := ⟨_,cutMul_mem s.ok t.ok,by
    obtain ⟨q,u⟩ := s.bound
    obtain ⟨r,v⟩ := t.bound
    refine ⟨qMul q r,?_⟩
    rw [← cut_mul_rational]
    exact subChain (mulRight s.ok (rationalCut_mem q) t.ok u)
      (cut_left_scale_mono (rationalCut_mem q) t.ok (rationalCut_mem r) v)⟩

instance nnSemiring : CommSemiring (NN M) where
  add_assoc a b c := NN.ext (cut_add_assoc a.ok b.ok c.ok)
  add_comm a b := NN.ext (cutAdd_comm a.ok b.ok)
  add_zero a := NN.ext (cut_add_zero a.ok)
  zero_add a := NN.ext ((cutAdd_comm (numerical_zero M) a.ok).trans (cut_add_zero a.ok))
  mul_assoc a b c := NN.ext (cut_mul_assoc a.ok b.ok c.ok)
  mul_comm a b := NN.ext (cutMul_comm a.ok b.ok)
  mul_zero a := NN.ext (cut_mul_zero a.ok)
  zero_mul a := NN.ext ((cutMul_comm (numerical_zero M) a.ok).trans (cut_mul_zero a.ok))
  mul_one a := NN.ext (cut_mul_one a.ok)
  one_mul a := NN.ext (unitMul a.ok)
  left_distrib a b c := NN.ext (cut_left_distrib a.ok b.ok c.ok)
  right_distrib a b c := NN.ext (mulSum a.ok b.ok c.ok)
  nsmul := nsmulRec

instance nnLE : LE (NN M) := ⟨fun s t => M.sub s.v t.v⟩
instance nnOrder : LinearOrder (NN M) where
  le_refl _ := subId _
  le_trans _ _ _ := subChain
  le_antisymm _ _ a b := NN.ext (eqSub a b)
  le_total s t := cut_comparable s.ok t.ok
  toDecidableLE := fun _ _ => propDecidable _

theorem nn_nonneg (s : NN M) : 0 ≤ s := subNil _
theorem rat_pos (q : QPos M) : 0 < rat q :=
  lt_of_le_of_ne (nn_nonneg _) fun h => rational_nonzero q (congrArg NN.v h.symm)

theorem nn_no_absorb (s : NN M) (q : QPos M) : ¬ s + rat q ≤ s := by
  obtain ⟨_,h⟩ := s.bound
  exact cut_rat_bounded_no_absorption s.ok h q

theorem nn_gap {s t : NN M} (h : s < t) : ∃ q : QPos M, s + rat q ≤ t :=
  reserve_gap t.ok s.ok (not_le.mpr h)

theorem nn_mono {s t : NN M} (h : s ≤ t) (r : NN M) : s+r ≤ t+r :=
  cut_add_mono s.ok r.ok t.ok r.ok h (subId _)

theorem nn_cancel {s t r : NN M} (h : s+r ≤ t+r) : s ≤ t := by
  by_contra bad
  obtain ⟨q,g⟩ := nn_gap (lt_of_not_ge bad)
  have e := le_trans (nn_mono g r) h
  rw [_root_.add_assoc,add_comm (rat q),← _root_.add_assoc] at e
  exact nn_no_absorb _ q e

theorem nn_scale {s t : NN M} (h : s ≤ t) (r : NN M) : r*s ≤ r*t :=
  cut_left_scale_mono r.ok s.ok t.ok h

theorem nn_strict {s t r : NN M} (hr : 0 < r) (h : s < t) : r*s < r*t := by
  apply lt_of_not_ge
  intro bad
  obtain ⟨p,hp⟩ := nn_gap hr
  rw [zero_add] at hp
  obtain ⟨q,hq⟩ := nn_gap h
  have a := le_trans (nn_scale hq r) bad
  rw [_root_.mul_add] at a
  have e := nn_scale hp (rat q)
  rw [mul_comm (rat q),mul_comm (rat q)] at e
  have g : rat p * rat q = rat (qMul p q) := NN.ext (cut_mul_rational p q)
  rw [g] at e
  apply nn_no_absorb (r*s) (qMul p q)
  rw [add_comm]
  exact le_trans (nn_mono e _) ((add_comm _ _).le.trans a)

instance nnStrict : IsStrictOrderedRing (NN M) where
  add_le_add_left _ _ := nn_mono
  le_of_add_le_add_left a b c h := by
    rw [add_comm a b,add_comm a c] at h
    exact nn_cancel h
  zero_le_one := nn_nonneg _
  exists_pair_ne := ⟨0,1,(rat_pos (qOne M)).ne⟩
  mul_lt_mul_of_pos_left _ h _ _ g := nn_strict h g
  mul_lt_mul_of_pos_right _ h a b g := by rw [mul_comm a,mul_comm b]; exact nn_strict h g
end IU881.Freeze.Block.Fourier
