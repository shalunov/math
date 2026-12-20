module
public import ResolvedRect


/-! Boundary -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {f : ℂ → ℂ} {c a r L l : ℝ} {z : ℂ}
variable {ε η : ℕ → ℝ}

def edgeSeq6 (l L : ℝ) (P : (ℕ → ℝ) → (ℕ → ℝ) → ℝ → Prop) :=
  ∀ ε η : ℕ → ℝ, Approach6 ε η → ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ᵐ x ∂volume.restrict (Set.Ioc l L), P (ε ∘ φ) (η ∘ φ) x
def converges6 (f : ℂ → ℂ) (c : ℝ) (ε η : ℕ → ℝ) (x : ℝ) :=
  Tendsto (fun n => f (at6 ε η n x)) atTop (𝓝 (c:ℂ))

theorem approachSub6 (v : Approach6 ε η) {φ : ℕ → ℕ} (h : StrictMono φ) :
    Approach6 (ε ∘ φ) (η ∘ φ) :=
  ⟨fun _ => v.ep _,fun _ => v.ht _,fun _ => v.cap _,v.small.comp h.tendsto_atTop,v.flat.comp h.tendsto_atTop⟩

theorem atUp6 (v : Approach6 ε η) (n : ℕ) (u : 0 < l) : 0 < (at6 ε η n l).im :=
  rayUp6 (rect6Q (v.ht _) u) (v.ep _)

theorem boundSeq6 (h : Below6 f c) (u : 0 < l) (b : l ≤ L) : edgeSeq6 l L (converges6 f c) := by
  intro ε η v
  let m := volume.restrict (Set.Ioc l L)
  have t : TendstoInMeasure m (arc6 f c ε η) atTop 0 := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro δ p
    simp only [Pi.zero_apply,sub_zero]
    have k := (rectEnergy6 h v u b).div_const (δ^2)
    rw [zero_div] at k
    apply squeeze_zero (fun _ => measureReal_nonneg) _ k
    intro n
    have i : Integrable (fun x => ‖arc6 f c ε η n x‖^2) m :=
      (((vCont6 h (v.ep n) (v.ht n) u (L:=L)).norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [le_div_iff₀ (sq_pos_of_pos p),mul_comm]
    apply le_trans _ (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) i (δ^2))
    exact mul_le_mul_of_nonneg_left (measureReal_mono (fun x e => pow_le_pow_left₀ p.le e _)) (sq_nonneg _)
  obtain ⟨φ,w,k⟩ := t.exists_seq_tendsto_ae
  refine ⟨φ,w,?_⟩
  filter_upwards [k,ae_restrict_mem measurableSet_Ioc] with x r hx
  exact fromProj6 r (Eventually.of_forall fun n => h.sign _ (atUp6 (approachSub6 v w) n (u.trans hx.1)))

theorem addSeq6 {P : (ℕ → ℝ) → (ℕ → ℝ) → ℝ → Prop}
    (q : Below6 f c) (u : 0 < l) (b : l ≤ L) (p : edgeSeq6 l L P) :
    edgeSeq6 l L (fun ε η x => converges6 f c ε η x ∧ P ε η x) := by
  intro ε η v
  obtain ⟨φ,w,k⟩ := boundSeq6 q u b ε η v
  obtain ⟨ψ,y,m⟩ := p _ _ (approachSub6 v w)
  refine ⟨φ ∘ ψ,w.comp y,?_⟩
  filter_upwards [k,m] with x e h
  unfold converges6 at e
  exact ⟨e.comp y.tendsto_atTop,h⟩

end Marked
end
end

/-! Select -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {f : ℂ → ℂ} {c a r L l : ℝ} {z : ℂ}
variable {ε η : ℕ → ℝ}

theorem select6 {D : ℕ → ℂ} (h : 0 < c) (p : ∀ n, 0 ≤ (D n).im)
    (v : Tendsto (fun n => (D n)^2) atTop (𝓝 ((c*Complex.I)^2))) :
    Tendsto D atTop (𝓝 (c*Complex.I)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at v ⊢
  have k := v.div_const c
  rw [zero_div] at k
  apply squeeze_zero (fun _ => norm_nonneg _) _ k
  intro n
  rw [le_div_iff₀ h, sq_sub_sq, norm_mul]
  have b := Complex.im_le_norm (D n + c*Complex.I)
  rw [Complex.add_im,Complex.mul_I_im,Complex.ofReal_re] at b
  rw [mul_comm]
  gcongr
  linarith [p n]

theorem quadLimit6 {B α m J : ℝ} {D P Q R W : ℕ → ℂ}
    (x : 0 < l) (e : Approach6 ε η) (b : 0 < B) (h : 0 < α^2*m) (t : B^2 = J/(α^2*m))
    (d : Tendsto D atTop (𝓝 0)) (p : ∀ n, 0 ≤ (D n).im)
    (q : Tendsto P atTop (𝓝 (J:ℂ))) {y v : ℝ} (k : Tendsto Q atTop (𝓝 (y:ℂ)))
    (o : Tendsto R atTop (𝓝 (m:ℂ))) (w : Tendsto W atTop (𝓝 (v:ℂ)))
    (idn : ∀ n, at6 ε η n l * (P n - 2*(α*D n)*Q n) =
      D n ^ 2 * (α:ℂ)^2 * (3*R n-2*m+2*(α*D n)*W n)) :
    Tendsto (fun n => D n/ε n) atTop (𝓝 ((↑(B*l):ℂ)*Complex.I)) := by
  have j := ((d.const_mul (α:ℂ)).const_mul 2)
  have a := (q.sub (j.mul k))
  have g := ((((o.const_mul 3).sub_const (2*(m:ℂ))).add (j.mul w)).const_mul ((α:ℂ)^2))
  simp only [mul_zero,zero_mul,sub_zero,add_zero,show (3:ℂ)*m-2*m = m by ring] at a g
  have n : (α:ℂ)^2*m ≠ 0 := by exact_mod_cast h.ne'
  have r : Tendsto (fun n => rect6 (η n) l) atTop (𝓝 (l*Complex.I)) := by
    simp_rw [rect6eq]
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp e.flat).add_const (l*Complex.I)
  have lim := ((r.pow 2).mul a).div g n
  have j' : (l*Complex.I)^2*J/((α:ℂ)^2*m) = ((↑(B*l):ℂ)*Complex.I)^2 := by
    rw [mul_div_assoc,←Complex.ofReal_pow,←Complex.ofReal_mul,←Complex.ofReal_div,←t]
    push_cast;ring
  rw [j'] at lim
  apply select6 (mul_pos b x)
  · intro i
    rw [Complex.div_ofReal_im];exact div_nonneg (p i) (e.ep i).le
  apply lim.congr'
  filter_upwards [g.eventually_ne n] with i hn
  let T := (α:ℂ)^2*(3*R i-2*m+2*(α*D i)*W i)
  have nt : T ≠ 0 := hn
  have ne : (ε i:ℂ) ≠ 0 := by exact_mod_cast (e.ep i).ne'
  change (rect6 (η i) l)^2*(P i-2*(α*D i)*Q i)/T = (D i/ε i)^2
  rw [div_pow, div_eq_div_iff nt (pow_ne_zero _ ne)]
  have s := idn i
  unfold at6 ray6 at s
  unfold T
  linear_combination s

end Marked
end
end

/-! Limit -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {Γ α B U : ℝ}
  {G : H → ℝ → ℝ} {N K : ℝ → ℝ}
  {σ τ γ : H → Measure ℝ} [∀ i, IsFiniteMeasure (τ i)]
  [∀ i, IsFiniteMeasure (γ i)]
variable (d : Base6 μ ν G K N σ α U) (g : Conditional6 γ G)
    (l : Slow6 G K N μ α U σ τ)
variable {z : ℂ}

def boundary6 (μ : Measure ℝ) (B : ℝ) (ε η : ℕ → ℝ) (x : ℝ) :=
  Tendsto (fun n => delta6 μ (at6 ε η n x)/ε n) atTop (𝓝 ((↑(B*x):ℂ)*Complex.I))

include d g l
theorem resolvedSeq6 (r : loading ν (susc G) α = 1)
    (p : 0 < α^2*um6 ν G 3) (b : 0 < B)
    (t : B^2 = (∫ i, target6 σ G N i ∂ν)/(α^2*um6 ν G 3))
    {a L : ℝ} (u : 0 < a) (o : a ≤ L) :
    edgeSeq6 a L (boundary6 μ B) := by
  have k := addSeq6 (belowS6 d) u o (addSeq6 (belowM6 d g l 0) u o
    (addSeq6 (belowM6 d g l 1) u o (addSeq6 (belowF6 d g 2) u o
      (boundSeq6 (belowF6 d g 3) u o))))
  intro ε η v
  obtain ⟨φ,y,w⟩ := k ε η v
  have j := approachSub6 v y
  refine ⟨φ,y,?_⟩
  filter_upwards [w,ae_restrict_mem measurableSet_Ioc] with x m hx
  obtain ⟨s,h,e,f,q⟩ := m
  unfold converges6 at *
  simp only [pow_zero,one_mul] at h
  have g' := u.trans hx.1
  have i (n) := atUp6 j n g'
  have a' := s.const_sub (chi6 μ:ℂ)
  rw [sub_self] at a'
  exact quadLimit6 g' j b p t a' (fun n => by
    rw [delta6,Complex.sub_im,Complex.ofReal_im,zero_sub];exact neg_nonneg.mpr ((belowS6 d).sign _ (i n)))
    h e f q (fun n => cancellation6 d g r (i n))


end Marked
end
end


#check Marked.approachSub6
#print axioms Marked.approachSub6
#check Marked.atUp6
#print axioms Marked.atUp6
#check Marked.boundSeq6
#print axioms Marked.boundSeq6
#check Marked.addSeq6
#print axioms Marked.addSeq6
#check Marked.select6
#print axioms Marked.select6
#check Marked.quadLimit6
#print axioms Marked.quadLimit6
#check Marked.resolvedSeq6
#print axioms Marked.resolvedSeq6
