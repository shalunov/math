module
public import SKRingContact

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {D K : Kern}

def ringDeficit (Γ β : ℝ) (K D : Kern) :=
  let X := shiftedMark (β^2/4) K D
  ringFree Γ β X - physicalF Γ β X

theorem deficit_limit (hg : 0 ≤ Γ) (hb : 0 < β) {A B : ℕ → Kern}
    (u : Tendsto A atTop (𝓝 K)) (v : Tendsto B atTop (𝓝 D)) :
    Tendsto (fun j => ringDeficit Γ β (A j) (B j)) atTop (𝓝 (ringDeficit Γ β K D)) := by
  have w := u.add (v.const_smul (2*(β^2/4)))
  exact ((ring_continuous hg hb).continuousAt.tendsto.comp w).sub
    ((corrected_cont hg hb (physicalF_exact hg hb)).continuousAt.tendsto.comp w)

theorem cap_obstruction (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    {w : ℝ} (d : PhysicalCap Γ hb (physicalF Γ β) w D) (p : 0 < ringDeficit Γ β 0 D) :
    ∃ e q δ : ℝ, 0 < e ∧ q ∈ Set.Ioc (0:ℝ) 1 ∧ 0 < δ ∧
    ∀ η : ℝ, 0 < η → ∃ b : ℝ, b ∈ Set.Ioo (0:ℝ) η ∧
      ∀ ζ : ℝ, 0 < ζ → ∃ (L Y : Kern), PositiveHarmonics hb ζ L ∧
        let K := b • probeMark hb w + L
        let X := shiftedMark (β^2/4) K Y
        CommonProbes β (physicalF Γ β) K ∧ Y ∈ optimizerSet β (physicalF Γ β) K ∧
        2*e < ringDeficit Γ β K Y ∧ ‖Y-D‖ < η ∧
        ∀ u : ℝ, 0 < u → ∃ᶠ n in atTop, 0 < n ∧ ∃ (a : ℕ → ℝ) (z : PowerDraw n),
          (∀ k, a k ∈ Set.Icc (1:ℝ) 2) ∧ z ∉ badPowers n ∧
          fixedGain Γ β X (commonTilt β γ a z) < physicalF Γ β X + u ∧
          δ < scalarFrequency Γ β X (commonTilt β γ a z) q δ := by
  let e := ringDeficit Γ β 0 D / 4
  have pe : 0 < e := by unfold e;positivity
  obtain ⟨q,δ,r,i,j,hr,t⟩ := scalar_witness hg hb pe
  obtain ⟨u,Y,s,y,g⟩ := d.2.2.2
  have b : Tendsto (fun l => u l • probeMark hb w) atTop (𝓝 0) := by
    simpa using s.smul_const (probeMark hb w)
  have a := deficit_limit hg hb b y
  refine ⟨e,q,δ,pe,i,j,?_⟩
  intro η hη
  obtain ⟨k,⟨⟨f,yd⟩,m⟩,l⟩ := ((((s.eventually (gt_mem_nhds hη)).and
    ((Metric.tendsto_nhds.mp y) _ (half_pos hη))).and
    (b.norm.eventually (gt_mem_nhds (show ‖(0:Kern)‖ < r by simpa)))).and
    (a.eventually (lt_mem_nhds (show 2*e < ringDeficit Γ β 0 D by unfold e;linarith)))).exists
  obtain ⟨pos,_,L,Z,c,z,x,_⟩ := g k
  refine ⟨u k,⟨pos,f⟩,?_⟩
  intro ζ hζ
  have v := c.const_add (u k • probeMark hb w)
  rw [add_zero] at v
  obtain ⟨l',⟨⟨p1,zd⟩,p2⟩,p3⟩ := (((((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually
    (gt_mem_nhds hζ)).and ((Metric.tendsto_nhds.mp z) _ (half_pos hη))).and (v.norm.eventually (gt_mem_nhds m))).and
    ((deficit_limit hg hb v z).eventually (lt_mem_nhds l))).exists
  obtain ⟨⟨o,c',b',s',d',m',y'⟩,co,op,_⟩ := x l'
  refine ⟨L l',Z l',⟨o.trans p1,c',b',s',d',m'.trans p1,y'⟩,?_⟩
  intro K X
  have hD := (dist_triangle (Z l') (Y k) D).trans_lt ((add_lt_add zd yd).trans_eq (add_halves η))
  rw [dist_eq_norm] at hD
  refine ⟨co,op,p3,hD,?_⟩
  intro ρ hρ
  refine ((matched_draw hg hb h X (lt_min pe hρ)).and_eventually
    ((t K p2.le _ op).and (small_powers h.2 hr))).mono ?_
  rintro n ⟨⟨hn,a',z',ha,mh,gg⟩,tt,ss⟩
  refine ⟨hn,a',z',ha,mh,gg.trans_le (add_le_add le_rfl (min_le_right ..)),
    tt _ (common_meas β γ a' z') (fun p => (uniform_cost hn mh β γ a' ha p).2.trans (ss z' mh)) ?_⟩
  change 2*e < ringFree Γ β X - physicalF Γ β X at p3
  change e < ringFree Γ β X - fixedGain Γ β X (commonTilt β γ a' z')
  linarith [min_le_left e ρ]

-- REPORTS
end SK
end
end
#check SK.deficit_limit
#print axioms SK.deficit_limit
#check SK.cap_obstruction
#print axioms SK.cap_obstruction
