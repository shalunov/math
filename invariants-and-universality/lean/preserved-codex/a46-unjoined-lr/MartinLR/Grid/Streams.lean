import MartinLR.Grid.Tables
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 300000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Tables

/-- Data from the finite density lemma. R is the leaf-weight denominator,
    Q the conditional probability denominator. The only dependence on
    the candidate tested by the sampler is through earlier prefixes. -/
structure Valid (U : Tables M) (L : Layout M) (H R Q : N M) : Prop where
  wt : ∀ i, i < L.size → sigma U.leaves (U.weight i) ≤ R
  cap : ∀ i, i < L.size → ∀ j, j < U.leaves →
    sigma U.words (U.prob i j) ≤ H*Q
  room : ∀ i, i < L.size → ∀ j, j < U.leaves → ∀ x, Cyl x (U.len i j) < U.words
  bounded : ∀ x i, i < L.size → U.score x i ≤ R*Q
  paid : ∀ x i, i < L.size → U.score x i ≤
    sigma U.leaves (fun j => U.weight i j * U.prob i j (Cyl x (U.len i j)))
  past : ∀ i, i < L.size → ∀ j, j < U.leaves → U.weight i j ≠ 0 →
    ∀ k, k < i → ∀ x y, Agree x y (U.len i j) → U.score x k = U.score y k

variable {L : Layout M} {U : Tables M} {H R Q : N M}

theorem Valid.cap_book (u : U.Valid L H R Q) (i : N M) (hi : i < L.size) :
    sigma U.book.slots (U.book.weight i) ≤ H*(R*Q) :=
  L.leaf_cap U.book (p:=U.prob) (A':=U.leaves) (W:=U.words) (ω:=U.weight) rfl
    U.wD u.wt (fun i _ j _ => U.prob_in i j) u.cap
    (fun i _ _ a _ h => U.slot_weight i a h) i hi

theorem Valid.fits (u : U.Valid L H R Q) (x : Real M) : L.Fits U.book (R*Q) (U.score x) := by
  apply L.leaf_fits U.book (π:=fun i j => Cyl x (U.len i j))
    (A':=U.leaves) (W:=U.words) (ω:=U.weight) (p:=U.prob)
    rfl (U.score_in x) (u.bounded x) (fun i _ => U.prefix_in x i) (u.paid x)
  intro i hi j hj c
  have w : U.weight i j ≠ 0 := fun e => c (by rw [e,←mul_eq,times0])
  have l := u.room i hi j hj x
  refine ⟨l,U.slot_weight _ hj l,fun k => ?_⟩
  rw [U.slot_trace i hj l]
  unfold earlier
  by_cases h : k < i
  · rw [ite_eq_left h,ite_eq_left h]
    exact (u.past i hi j hj w k h _ _ (agreeCyl (sample_mem _))).symm
  rw [ite_eq_right h,ite_eq_right h]

/-- Sufficient conditions in the notation of the manuscript. D i is
    the cutoff through the last leaf at i. A padded leaf can be ignored
    when its weight vanishes. No score bounds or trace consistency have
    to be established separately. -/
theorem valid_of_prefix {D : Fn M}
    (wt : ∀ i, i < L.size → sigma U.leaves (U.weight i) ≤ R)
    (cap : ∀ i, i < L.size → ∀ j, j < U.leaves → sigma U.words (U.prob i j) ≤ H*Q)
    (bound : ∀ i, i < L.size → ∀ j, j < U.leaves → ∀ w, w < U.words → U.prob i j w ≤ Q)
    (room : ∀ i, i < L.size → ∀ j, j < U.leaves → lastWord (U.len i j) < U.words)
    (paid : ∀ x i, i < L.size → U.score x i ≤
      sigma U.leaves (fun j => U.weight i j * U.prob i j (Cyl x (U.len i j))))
    (ordered : ∀ i, i < L.size → ∀ j, j < U.leaves → U.weight i j ≠ 0 →
      ∀ k, k < i → D k ≤ U.len i j)
    (locality : ∀ k, k < L.size → ∀ x y, Agree x y (D k) → U.score x k = U.score y k) :
    U.Valid L H R Q := by
  have fit (i) (hi : i < L.size) (j) (hj : j < U.leaves) (x : Real M) :
      Cyl x (U.len i j) < U.words := llt (level_le _ _ ⟨x,rfl⟩) (room i hi j hj)
  refine ⟨wt,cap,fit,?_,paid,?_⟩
  · intro x i hi
    have r := Matrix.row (f:=U.weight) U.wD i
    apply ll (paid x i hi)
    apply ll _ (mul_rle (wt i hi) _)
    rw [←sum_rmul r]
    exact sigma_mono (U.prefix_in x i) (fnProd r (inside_const _))
      (fun j hj => mul_lle _ (bound i hi j hj _ (fit i hi j hj x)))
  intro i hi j hj c k hk x y e
  exact locality k (tll hk (le_of_lt hi)) x y (e.mono (ordered i hi j hj c k hk))

/-- A single event, determined before any actual stream is supplied.
    This is uniform over model reals even when the choice of stream
    depends on the entire outcome. -/
theorem all_streams (p : Plan M) (u : U.Valid p.layout p.H R Q) (r : 0 < R) (q : 0 < Q) :
    let L := p.layout
    let Bad := L.Exception U.book (R*Q) p.inverse p.trials
    LocalPred M Bad ∧
    pow (6*p.s)*totalWords L.atoms p.trials (fun w => bit (Bad w)) ≤
      2*volume L.atoms p.trials ∧
    ∀ w, Box p.trials L.atoms w → ¬Bad w →
      p.inverse*sigma L.size (fun i => bit (L.Occupied p.trials w i)) < 4*L.size ∧
      (∀ i j x, i < p.trials → j < p.trials →
        L.Covers (look w i) x → L.Covers (look w j) x → i = j) ∧
      ∀ x : Real M, 12*(L.size*(R*Q)) < p.inverse*sigma L.size (U.score x) →
        ∃ j l a, p.Selected w j l a ∧ ∀ k, k < L.fan →
          L.width l*(R*Q) < p.inverse*block (U.score x) (L.width l) (a*L.fan+k) ∧
          ∃ y, y < L.width l ∧ 0 < U.score x ((a*L.fan+k)*L.width l+y) := by
  obtain ⟨d,b,g⟩ := p.density U.book (mul_pos r q) u.cap_book
  refine ⟨d,b,?_⟩
  intro w a h
  obtain ⟨s,t,v⟩ := g w a h
  exact ⟨s,t,fun x => v _ (u.fits x)⟩
end Tables

end MartinLR.Grid
