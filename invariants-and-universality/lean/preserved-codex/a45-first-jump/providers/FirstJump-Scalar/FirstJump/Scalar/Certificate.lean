import FirstJump.Scalar.Grid
import FirstJump.Scalar.Moving
import FirstJump.Scalar.Tests

open Set Filter
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.Chapter8.MissingMass (split)
open RR.Binary (num num_eq)
open scoped Classical Topology
namespace FirstJump.Scalar
noncomputable section
local notation "R" => ActualTotalRecursiveIn

def failGrid (D s t b m : ℕ) : Prop :=
  numerator D (s+1) (t+1) (b+1) < scaled D m ∨
    scaled D (m+1) < numerator D s t b

def apart (r w m : Tape) (n : ℕ) : Prop :=
  failGrid (2^n) (num (split r).1 n) (num (split r).2 n) (num w n) (num m n)

theorem failGrid_exact {D s t b m : ℕ} (hD : 0 < D) (hb : b < D) :
    failGrid D s t b m ↔
    poly ((s+1)/(D:ℝ)) ((t+1)/D) ((b+1)/D) < m/D ∨
      (m+1)/(D:ℝ) < poly (s/D) (t/D) (b/D) := by
  have h := numerator_exact (s:=s+1) (t:=t+1) hD (Nat.succ_le_of_lt hb)
  have k := scaled_exact (m:=m+1) hD
  push_cast at h k
  rw [h,k,numerator_exact hD hb.le,scaled_exact hD,
    div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < 8*D^4),
    div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < 8*D^4),
    Nat.cast_lt,Nat.cast_lt]
  rfl

theorem apart_iff (r w m : Tape) (n : ℕ) :
    apart r w m n ↔
      poly (hi (split r).1 n) (hi (split r).2 n) (hi w n) < lo m n ∨
      hi m n < poly (lo (split r).1 n) (lo (split r).2 n) (lo w n) := by
  simpa only [lo,hi,Nat.cast_pow,Nat.cast_ofNat,apart] using
    (failGrid_exact (s:=num (split r).1 n) (t:=num (split r).2 n) (m:=num m n)
      (by positivity) (num_lt_pow w n))

theorem apart_exact (r w m : Tape) : ¬ Rel r w m ↔ ∃ n, apart r w m n := by
  have ltend (s t b : Tape) :
      Tendsto (fun n => poly (lo s n) (lo t n) (lo b n)) atTop
        (𝓝 (poly (val s) (val t) (val b))) := by
    unfold poly g
    exact (lower_limit b).add ((tendsto_const_nhds.mul
      ((lower_limit b).mul (tendsto_const_nhds.sub (lower_limit b)))).mul
        ((lower_limit s).add ((lower_limit b).mul (lower_limit t))))
  have utend (s t b : Tape) :
      Tendsto (fun n => poly (hi s n) (hi t n) (hi b n)) atTop
        (𝓝 (poly (val s) (val t) (val b))) := by
    unfold poly g
    exact (upper_limit b).add ((tendsto_const_nhds.mul
      ((upper_limit b).mul (tendsto_const_nhds.sub (upper_limit b)))).mul
        ((upper_limit s).add ((upper_limit b).mul (upper_limit t))))
  simp_rw [apart_iff]
  constructor
  · intro h
    rcases lt_or_gt_of_ne (show val m ≠ ψ r (val w) from h) with lt|gt
    · obtain ⟨n,hn⟩ := (Filter.Tendsto.eventually_lt (upper_limit m)
        (ltend (split r).1 (split r).2 w) lt).exists
      exact ⟨n,Or.inr hn⟩
    obtain ⟨n,hn⟩ := (Filter.Tendsto.eventually_lt
      (utend (split r).1 (split r).2 w) (lower_limit m) gt).exists
    exact ⟨n,Or.inl hn⟩
  rintro ⟨n,h⟩ e
  have l (v : Tape) : lo v n ∈ Icc (0:ℝ) 1 :=
    ⟨(lo_hi_mem v n).1,(enclosed v n).1.trans (val_mem v).2⟩
  have u (v : Tape) : hi v n ∈ Icc (0:ℝ) 1 :=
    ⟨(val_mem v).1.trans (enclosed v n).2,(lo_hi_mem v n).2⟩
  rcases h with h|h
  · have c := poly_le_poly (val_mem (split r).1) (val_mem (split r).2) (val_mem w) (u w)
      (enclosed _ n).2 (enclosed _ n).2 (enclosed _ n).2
    exact (lt_irrefl (val m)) (((e.le.trans c).trans_lt h).trans_le (enclosed m n).1)
  have c := poly_le_poly (l (split r).1) (l (split r).2) (l w) (val_mem w)
    (enclosed _ n).1 (enclosed _ n).1 (enclosed _ n).1
  exact (lt_irrefl (val m)) (((enclosed m n).2.trans_lt h).trans_le (c.trans e.ge))

theorem apart_prefix {r r' w w' m m' : Tape} {n : ℕ}
    (hr : ∀ i < 2*n, r i = r' i) (hw : ∀ i < n, w i = w' i)
    (hm : ∀ i < n, m i = m' i) : apart r w m n ↔ apart r' w' m' n := by
  have a : num (split r).1 n = num (split r').1 n :=
    num_eq (fun i hi => hr (2*i) (by omega))
  have b : num (split r).2 n = num (split r').2 n :=
    num_eq (fun i hi => hr (2*i+1) (by omega))
  rw [apart,apart,a,b,num_eq hw,num_eq hm]

variable {O : Set (ℕ →. ℕ)} {D s t b m n k : ℕ → ℕ}

theorem numerator_rec (hD : R O D) (hs : R O s) (ht : R O t) (hb : R O b) :
    R O (fun i => numerator (D i) (s i) (t i) (b i)) :=
  .sum (product (product (product (product (.const 8) hb) hD) hD) hD)
    (product (product hb (hD.diff hb)) ((product hs hD).sum (product hb ht)))

theorem scaled_rec (hD : R O D) (hm : R O m) :
    R O (fun i => scaled (D i) (m i)) :=
  product (product (product (product (.const 8) hm) hD) hD) hD

theorem failGrid_check (hD : R O D) (hs : R O s) (ht : R O t) (hb : R O b) (hm : R O m) :
    Check O (fun i => failGrid (D i) (s i) (t i) (b i) (m i)) :=
  (Check.lt (numerator_rec hD (hs.sum (.const 1)) (ht.sum (.const 1)) (hb.sum (.const 1)))
    (scaled_rec hD hm)).or
      (Check.lt (scaled_rec hD (hm.sum (.const 1))) (numerator_rec hD hs ht hb))

theorem num_oracle {r : Tape} (hr : R O (tapeNat r)) (hn : R O n) :
    R O (fun i => num r (n i)) :=
  loop (fun _ j => num r j) (fun _ j v => 2*v + tapeNat r j) .zero
    (.sum (product (.const 2) (projR .right)) (hr.comp (projL .right)))
    (fun _ _ => rfl) (.const 0) hn

theorem apart_check {r x : Tape} (hr : ActualTuringLe r x)
    (hb : R (tapeOracle x) b) (hm : R (tapeOracle x) m) (hn : R (tapeOracle x) n) :
    Check (tapeOracle x) (fun i => apart r (b i).testBit (m i).testBit (n i)) := by
  have h : R (tapeOracle x) (tapeNat r) := hr
  exact failGrid_check (twoPow hn)
    (num_oracle (r:=(split r).1) (h.comp (product (.const 2) .id)) hn)
    (num_oracle (r:=(split r).2) (h.comp ((product (.const 2) .id).sum (.const 1))) hn)
    (num_rec hb hn) (num_rec hm hn)

end
end FirstJump.Scalar
