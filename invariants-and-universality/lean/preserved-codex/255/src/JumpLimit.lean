import JumpStep

open Set Filter Function TopologicalSpace MeasureTheory
open scoped Topology
open InvariantsUniversality.LeastSupports.IdealField

namespace InvariantsUniversality.LeastSupports.IdealJumpPortable

variable {L Y P : Type} [Countable L] [MetricSpace Y] [MeasurableSpace Y]
  {e : ℕ ≃ (L × ℕ) × ℕ} {a : Plan e Y P} {n : ℕ}


def inTag (a : Plan e Y P) (j : P) : Set ((CellBase L × Y) × Witness) :=
  a.W ∩ {q | q.1.2 ∈ a.tag j}

/-- At rank zero we can restrict the closed witness relation to
the clopen component before taking the common limit. -/
theorem restrict_zero (j : P) {x : CellBase L} {y : Y} {p : Word}
    (hy : y ∈ a.tag j) (h : (x,y) ∈ stage a.W 0 p) :
    (x,y) ∈ stage (inTag a j) 0 p := by
  rw [stage_zero] at h ⊢
  apply mem_closure_iff.2
  intro O ho hx
  obtain ⟨q,⟨hq,hq'⟩,w,hw,hw'⟩ := mem_closure_iff.1 h
    (O ∩ Prod.snd ⁻¹' a.tag j) (ho.inter ((a.clopen j).isOpen.preimage continuous_snd))
    ⟨hx,hy⟩
  exact ⟨q,hq,w,hw,hw',hq'⟩

noncomputable def run (a : Plan e Y P) (adv : ∀ n, ∀ l : Frame a n, Step l) :
    ∀ n, Frame a n
  | 0 => startFrame a
  | n+1 => (adv n (run a adv n)).out

theorem patch_limit [CompleteSpace Y] (adv : ∀ n, ∀ l : Frame a n, Step l)
    (r : CellBase L → CellBase L) (d : Parameters L)
    (hd : ∀ n, d ∈ (run a adv n).base)
    (hlim : ∀ x, Tendsto (fun n => (run a adv n).cols d ((run a adv n).idx x))
      atTop (𝓝 (r x))) (j : P) :
    ∃ y ∈ a.tag j, ∀ x, (r (a.route j x),y) ∈ projectionAt a.W emptyWord := by
  let t := a.start j
  let l (n : ℕ) := run a adv (t+n)
  let step (n : ℕ) := adv (t+n) (l n)
  let idx (n : ℕ) (x : CellBase L) := (l n).idx (a.route j x)
  let U (n : ℕ) := (l n).U j
  let v (n : ℕ) (x : CellBase L) (b : Parameters L) := (l n).cols b (idx n x)
  let p (n : ℕ) (x : CellBase L) := (l n).p j (idx n x)
  have hW : IsClosed (inTag a j) :=
    a.closed.inter ((a.clopen j).isClosed.preimage (continuous_snd.comp continuous_fst))
  have init := (l 0).init j le_rfl
  have nest (n : ℕ) : U (n+1) ⊆ U n :=
    subset_closure.trans ((step n).nest j (Nat.le_add_right t n))
  have sub (n : ℕ) : U n ⊆ a.tag j :=
    (antitone_nat_of_succ_le nest (Nat.zero_le n)).trans (init.1.subset)
  have sml (n : ℕ) : ∀ y ∈ U (n+1), ∀ z ∈ U (n+1), dist y z < 1 / ((n:ℝ)+1) := by
    intro y hy z hz
    apply ((step n).small j (Nat.le_add_right t n) y hy z hz).trans_le
    exact one_div_le_one_div_of_le (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
      (add_le_add_left (Nat.cast_le.2 (Nat.le_add_left n t)) _)
  have gen (n : ℕ) : ∀ᶠ b in residual (Parameters L), b ∈ (l n).base →
      ∃ y ∈ U n, ∀ x, (v n x b,y) ∈ stage (inTag a j) 0 (p n x) := by
    have hz : (Iio (0 : Ordinal.{0})).Countable := by simp
    filter_upwards [(l n).current j (Nat.le_add_right t n) 0 hz] with b hb
    intro hbA
    have pos := hb hbA
    have hne := nonempty_iff_ne_empty.2 (show patch a.W (l n).cols (l n).roster
        (l n).U (l n).p 0 j b ≠ ∅ from fun h => pos (h.symm ▸ a.ideal.empty b.1))
    obtain ⟨y,hy,hm⟩ := hne
    refine ⟨y,hy,fun x => restrict_zero j (sub n hy) ?_⟩
    exact hm (idx n x) (((l n).roster_iff j _).2 ⟨x,rfl⟩)
  have vl (x : CellBase L) : Tendsto (fun n => v n x d) atTop (𝓝 (r (a.route j x))) :=
    (hlim (a.route j x)).comp (tendsto_atTop_mono (fun n => Nat.le_add_left n t)
      (tendsto_id : Tendsto (fun n : ℕ => n) atTop atTop))
  obtain ⟨y,hy⟩ := common_limit hW rfl (r ∘ a.route j) v d p (fun n => (l n).base)
    U (fun n => (l n).clopen.isOpen) (fun n => hd (t+n)) (fun n x => (l n).cont (idx n x))
    vl (fun x => init.2 (idx 0 x))
    (fun n x => (step n).extend j (Nat.le_add_right t n) (a.route j x)) nest sml gen
  obtain ⟨_,_,_,hyt⟩ := hy (fun _ _ => false)
  refine ⟨y,hyt,fun x => ?_⟩
  obtain ⟨w,hw,hm,_⟩ := hy x
  exact ⟨w,hw,hm⟩

end InvariantsUniversality.LeastSupports.IdealJumpPortable
