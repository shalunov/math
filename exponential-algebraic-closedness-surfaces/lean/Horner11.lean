module
public import Query11
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Path.RealSigns
variable {α : Type} {A : Params α} {p q : α × ℝ → ℝ}

inductive Horner (A : Params α) : (α × ℝ → ℝ) → Prop
  | zero : Horner A (fun _ => 0)
  | next {c : α → ℝ} {p : α × ℝ → ℝ} :
    A.test c → Horner A p → Horner A (fun z => c z.1 + z.2 * p z)

theorem Horner.coeff {c : α → ℝ} (h : A.test c) : Horner A (fun z => c z.1) := by
  simpa using Horner.next h Horner.zero

theorem Horner.add (hp : Horner A p) (hq : Horner A q) : Horner A (fun z => p z + q z) := by
  induction hp generalizing q with
  | zero => simpa using hq
  | @next a f ha hf ih =>
    cases hq with
    | zero => simpa using Horner.next ha hf
    | @next b g hb hg =>
      convert Horner.next (A.add ha hb) (ih hg) using 1
      funext z
      ring

theorem Horner.smul {c : α → ℝ} (hc : A.test c) (hp : Horner A p) :
    Horner A (fun z => c z.1 * p z) := by
  induction hp with
  | zero => simp only [mul_zero]; exact .zero
  | next a _ ih =>
    convert Horner.next (A.mul hc a) ih using 1
    funext z
    ring

theorem Horner.mul (hp : Horner A p) (hq : Horner A q) : Horner A (fun z => p z * q z) := by
  induction hp with
  | zero => simp only [zero_mul]; exact .zero
  | next a _ ih =>
    convert (Horner.smul a hq).add (Horner.next (A.const 0) ih) using 1
    funext z
    ring

theorem shifted (hp : Poly A p) (d : ℝ) :
    Horner (up A) (fun z => p (z.1.1,z.1.2 + z.2*d)) := by
  induction hp with
  | @coeff f h => exact Horner.coeff (A := up A) (c := fun z => f z.1) (Poly.coeff h)
  | var => exact .next Poly.var (.coeff ((up A).const d))
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

theorem Horner.cont (hp : Horner A p) (x : α) : Continuous fun t : ℝ => p (x,t) := by
  induction hp with
  | zero => exact continuous_const
  | @next c f _ _ ih => exact (continuous_const (y := c x)).add (continuous_id.mul ih)

/-- The first nonzero coefficient controls the sign to the right of zero.
    An identically vanishing specialization is allowed. -/
theorem Horner.right (hp : Horner A p) :
    ∃ B : α → Prop, Semi A B ∧ ∀ x, ∀ᶠ t in 𝓝[>] (0:ℝ), (0 < p (x,t) ↔ B x) := by
  induction hp with
  | zero =>
    exact ⟨fun _ => 0 < (0:ℝ),.pos (A.const 0),fun _ => Eventually.of_forall fun _ => Iff.rfl⟩
  | @next c f hc hf ih =>
    obtain ⟨B,hB,h⟩ := ih
    refine ⟨_,(Semi.pos hc).disj ((nonzero hc).neg.conj hB),fun x => ?_⟩
    have lim : Tendsto (fun t => c x + t * f (x,t)) (𝓝[>] (0:ℝ)) (𝓝 (c x)) := by
      simpa using ((Horner.next hc hf).cont x).continuousWithinAt
        (x := (0:ℝ)) (s := Ioi 0) |>.tendsto
    rcases lt_trichotomy (c x) 0 with hn|hz|hpos
    · filter_upwards [lim.eventually_lt_const hn] with t ht
      exact iff_of_false ht.not_gt (by simp [hn.ne,hn.not_gt])
    · filter_upwards [h x,self_mem_nhdsWithin] with t ht ha
      have hpos : (0:ℝ) < t := ha
      simpa [hz,hpos] using ht
    filter_upwards [lim.eventually_const_lt hpos] with t ht
    exact iff_of_true ht (.inl hpos)

theorem side {P : α × ℝ → Prop} (h : Semi (up A) P) (d : ℝ) :
    ∃ B : α × ℝ → Prop, Semi (up A) B ∧ ∀ x y, ∀ᶠ t in 𝓝[>] (0:ℝ),
      (P (x,y + t*d) ↔ B (x,y)) := by
  induction h with
  | pos hf =>
    obtain ⟨B,hB,h⟩ := (shifted (A := A) hf d).right
    exact ⟨B,hB,fun x y => h (x,y)⟩
  | neg _ ih =>
    obtain ⟨B,hB,h⟩ := ih
    exact ⟨_,hB.neg,fun x y => (h x y).mono fun _ e => not_congr e⟩
  | conj _ _ i j =>
    obtain ⟨B,hB,h⟩ := i
    obtain ⟨C,hC,k⟩ := j
    exact ⟨_,hB.conj hC,fun x y => ((h x y).and (k x y)).mono fun _ e => and_congr e.1 e.2⟩
end EAC.ResultI.Count.HP.Path.RealSigns
end
