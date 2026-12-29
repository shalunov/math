import RR.ModelDrawProbe
import RR.ModelRowEmbedding
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Trial
variable (c : Coins m) (p q : Op M)

def Table (r : Op M) := ∀ w t k : N M,
  bit (Listing.fixed r) (triple w t k) = 1 ↔
    says c p q (lo w) (hi w) k (Listing.fixed r) (Listing.record t)

theorem table : ∃ r, Table c p q r := by
  obtain ⟨r,g⟩ := says_test c p q (produces_input M)
    ((produces_record M).pre ident.right.left) ident.left.left ident.left.right ident.right.right
  refine ⟨r,fun w t k => ?_⟩
  have h := g (triple w t k) (Listing.fixed r)
  rw [←run_spec,run_fixed] at h
  simpa only [triple,lo_cp,hi_cp] using h.symm

theorem exact_row {r : Op M} (d : Table c p q r) (w k : N M) (x : Real M) :
    bit (readRow (Listing.fixed r) w x) k = 1 ↔
      says c p q (lo w) (hi w) k (Listing.fixed r) x := by
  obtain ⟨z,g⟩ := says_test c p q (produces_fixed r) (produces_input M)
    (kon (lo w)) (kon (hi w)) ident
  have e (x) : says c p q (lo w) (hi w) k (Listing.fixed r) x ↔ bit (run z x) k = 1 :=
    (g k x).trans (run_spec _ _ _).symm
  rw [readRow_spec,Query,e,finite_run]
  unfold Table at d
  simp only [d,e]

def trial (z : Op M) (x : Real M) (n w : N M) (y : Real M) :=
  applyAt z (cp n w) (buffer x y)

theorem trialD {X Y : Γ → Real M} {I J : Γ → N M}
    (z : Op M) (v : RV A X) (n : Num A I) (w : Num A J) (t : RV A Y) :
    RV A (fun a => trial z (X a) (I a) (J a) (Y a)) :=
  applyD z (n.cp w) (bufferD v t)

theorem branchD (z : Op M) (x : Real M) (n w : N M) :
    FamilyD M (fun i => trial z x n (Engine.node i w)) :=
  fun i y => trialD z (RV.const _) (Num.const _) (i.cp (Num.const _)).s y

def Solves (z : Op M) :=
  (∀ x w y, trial z x 0 w y = applyAt p w x) ∧
  (∀ x n w, trial z x (S n) w = foldRows c q (fun i => trial z x n (Engine.node i w)))

theorem bank : ∃ z, Solves c p q z := by
  obtain ⟨r,d⟩ := table c p q
  obtain ⟨z,g⟩ := (produces_fixed r).read ident (produces_input M)
  have h (w : N M) (x : Real M) : applyAt z w x = readRow (Listing.fixed r) w x := by
    apply Real.by_mem
    intro k
    rw [←bit_one,←bit_one,apply_bit,run_spec]
    simpa only [lo_cp,hi_cp] using (g (cp w k) x).symm
  refine ⟨z,?_,?_⟩
  · intro x w y
    apply Real.by_mem
    intro k
    rw [←bit_one,←bit_one,trial,h,exact_row c p q d,lo_cp,hi_cp]
    simp only [says,first,ne_eq,not_true_eq_false,false_and,true_and,or_false]
  intro x n w
  funext y
  let L := fun i => applyAt q i (trial z x n (Engine.node i w) (lane (S i) y))
  have l : RowsD L := fun i => applyD q i (branchD z x n w i (laneD i.s (RV.const y)))
  apply Real.by_mem
  intro k
  rw [←bit_one,←bit_one,trial,h,exact_row c p q d,lo_cp,hi_cp]
  change _ ↔ bit (threshold (eight m) (five m) (c.draw y) L) k = 1
  rw [threshold_spec l,←Sle]
  simp only [says,sn,ne_eq,not_false_eq_true,true_and,false_and,false_or,pred_s,wins]
  have eq (i) : atChild q n w i (Listing.fixed r) (buffer x y) = L i := by
    unfold L atChild trial
    rw [descend_buffer,h]
  simp only [eq]
  constructor
  · rintro ⟨j,t,a,b⟩
    rw [(sees_draw c _ t x y).mp a]
    exact b
  intro b
  have t := (c.get y).1
  exact ⟨_,t,(sees_draw c _ t x y).mpr rfl,b⟩

/-- A single ordinary positive enumeration test for a trial bit
when the random seed is given by an internal finite word. -/
theorem trial_test (z : Op M) {a b f g : Fn M}
    (u : Computes (Null M) a) (v : Computes (Null M) b)
    (e : Computes (Null M) f) (t : Computes (Null M) g) :
    Test (fun i x => bit (trial z x (a i) (b i) (sample (f i))) (g i) = 1) :=
  ((buffer_sample e).op z (u.pair v)).get ident t

end Trial

end Shift
end Lottery
end Listing
end RR.Internal
