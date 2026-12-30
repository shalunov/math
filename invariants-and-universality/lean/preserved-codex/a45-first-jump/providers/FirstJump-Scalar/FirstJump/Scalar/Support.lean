import FirstJump.Scalar.Graph
open Set Filter MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.JPCube (fairHaar exists_prefix)
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open RR.Binary (num num_eq)
open scoped Classical Topology
namespace FirstJump.Scalar
noncomputable section
variable {r z w : Tape}

theorem continuousAt_T (hi' : Irrational (val (T r w))) :
    ContinuousAt (fun p : Tape × Tape => T p.1 p.2) (r,w) := by
  rw [ContinuousAt,tendsto_def]
  intro U hU
  obtain ⟨V,hV,op,hv⟩ := mem_nhds_iff.mp hU
  obtain ⟨n,_,h⟩ := exists_prefix op hv 0
  let z := T r w
  have a : val z ≠ lo z n := fun e =>
    hi' ⟨(num z n:ℚ) / 2^n, by push_cast; exact e.symm⟩
  have b : val z ≠ hi z n := fun e =>
    hi' ⟨((num z n:ℚ)+1) / 2^n, by push_cast; exact e.symm⟩
  have inside : val z ∈ Ioo (lo z n) (hi z n) :=
    ⟨lt_of_le_of_ne (enclosed _ _).1 a.symm,lt_of_le_of_ne (enclosed _ _).2 b⟩
  have q := continuous_scalar.continuousAt (x:=(r,w))
  have near : ψ r (val w) ∈ Ioo (lo z n) (hi z n) := by
    rw [← show val z = ψ r (val w) from T_rel _ _]
    exact inside
  refine mem_of_superset (q (isOpen_Ioo.mem_nhds near)) ?_
  intro p hp
  apply hV
  apply h
  apply PiNat.mem_cylinder_iff.mpr
  apply prefix_inside
  rw [show val (T p.1 p.2) = ψ p.1 (val p.2) from T_rel _ _]
  exact hp

theorem ae_continuousAt_T (hw : val w ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ r ∂fairHaar, ContinuousAt (fun p : Tape × Tape => T p.1 p.2) (r,w) :=
  (ae_irrational_T hw).mono fun _ => continuousAt_T

theorem ae_joint_unique {w z : Tape} (hw : val w ∈ Ioo (0:ℝ) 1)
    (hz : val z ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ r ∂fairHaar, (∀ m, Rel r w m → m = T r w) ∧ (∀ u, Rel r z u → u = T r z) :=
  (ae_unique_T hw).and (ae_unique_T hz)

theorem exists_strip (hz : Irrational (val z)) : ∃ l ≥ 3, z ∈ strip l := by
  have a : 0 < val z := lt_of_le_of_ne (val_mem z).1 hz.ne_zero.symm
  have b : 0 < 1-val z := sub_pos.mpr (lt_of_le_of_ne (val_mem z).2 hz.ne_one)
  obtain ⟨l,hl⟩ := exists_nat_gt (max 3 (max (1/val z) (1/(1-val z))))
  obtain ⟨h3,h1,h2⟩ := (max_lt_iff.mp hl).imp_right max_lt_iff.mp
  have lp : (0:ℝ) < l := by linarith
  exact ⟨l,by exact_mod_cast h3.le,
    (div_le_iff₀ lp).mpr (by linarith [(div_lt_iff₀ a).mp h1]),
    by linarith [(div_le_iff₀ lp).mpr (show 1 ≤ (1-val z)*l by
      linarith [(div_lt_iff₀ b).mp h2])]⟩

theorem strip_closed (l : ℕ) : IsClosed (strip l) :=
  isClosed_Icc.preimage continuous_val

def outsideStrip (k n : ℕ) (w : Tape) :=
  (k+3)*(num w n+1) < 2^n ∨ (k+3)*2^n < (k+3)*num w n + 2^n

theorem strip_effectively_closed :
    ∃ f : ℕ →. ℕ, Nat.RecursiveIn ∅ f ∧ ∀ k, oracleEnumeratedLevel f k = (strip (k+3))ᶜ := by
  have h : ReadCode ∅ outsideStrip := by
    constructor
    · intro _ _ _ _ e
      unfold outsideStrip
      rw [num_eq e]
      exact id
    intro k n y hk hn hy
    have l := hk.sum (.const 3)
    have d := twoPow hn
    have m := num_rec hy hn
    exact RR.Enum.semi_check ((Check.lt (product l (m.sum (.const 1))) d).or
      (Check.lt (product l d) ((product l m).sum d)))
  obtain ⟨f,hf,e⟩ := enumerate_in h
  refine ⟨f,hf,fun k => ?_⟩
  rw [e]
  ext w
  have u := RR.Binary.upper w (k+3) 1 0
  have t := RR.Binary.lower w (k+3) (k+3) 1
  simp only [Nat.cast_zero,Nat.cast_one,add_zero,zero_mul,one_mul] at u t
  have p : (0:ℝ) < (↑(k+3:ℕ):ℝ) := by positivity
  have q : 1 - 1/(↑(k+3:ℕ):ℝ) < val w ↔ (↑(k+3:ℕ):ℝ) < (↑(k+3:ℕ):ℝ) * val w + 1 := by
    rw [sub_lt_comm,lt_div_iff₀ p]
    constructor <;> intro a <;> linarith
  simp only [mem_ofPred_eq,outsideStrip,exists_or,mem_compl_iff,strip,mem_preimage,mem_Icc,
    not_and_or,not_le,q,lt_div_iff₀ p,mul_comm (val w),← u,← t]
  rfl

theorem closed_pullback_family {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {K : X → Set Tape} {r : X → Tape} (hr : Continuous r)
    (hk : IsClosed {p : X × Tape | p.2 ∈ K p.1}) :
    IsClosed {p : X × Tape | p.2 ∈ pullback (r p.1) (K p.1)} := by
  have h : IsClosed {p : (X × Tape) × Tape |
      p.2 ∈ K p.1.1 ∧ Rel (r p.1.1) p.1.2 p.2} :=
    (hk.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
      (closed_Rel.preimage ((hr.comp continuous_fst.fst).prodMk
        (continuous_fst.snd.prodMk continuous_snd)))
  convert (h.isCompact.image continuous_fst).isClosed using 1
  ext p
  simp [pullback]

end
end FirstJump.Scalar
