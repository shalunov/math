import ImageRadii1796

noncomputable section
namespace IU1796.WordHost
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension UniformSpace
open FixedCardinal FixedCardinal.SectionHost IU1796.Selector
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}}

attribute [local instance] realSpace restricted codedSpace
variable {X : Axis.{u}} {V : Field.{u}} {r : ℝ} {J : Type u}

def Excluded (G : Generic M C.{u}) (F : Subfield ℝ) (h : Selector.Closed M)
    {D : Type u} [NormedAddCommGroup D] [NormedSpace ℚ D]
    (P : IU1796.Presentation G Label.{u} D) (S : Submodule F (Completion D))
    (b : Selector.Row.{u}) : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℚ E]
    (π : Selector.carrier h →ₗ[ℚ] E) (Q : IU1796.Presentation G Label.{u} E)
    (T : Submodule F (Completion E)), Form h G b π → Presented h b π Q →
      Completes Q T → ¬NamedAdd P Q S T

set_option maxHeartbeats 600000 in
theorem excluded (A : BitTable X) (l : Gen X → Label.{u}) (f : Frame V r)
    (hr : 2 < r) (rec : ∀ z, IU179.Records (sample A z) r (V.v z ∘ l))
    (b : J → Selector.Row.{u}) (sep : Separates b A) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ (h : Selector.Closed M) (F : Subfield ℝ)
      (D : Type u) [NormedAddCommGroup D] [NormedSpace ℚ D]
      (π : Selector.carrier h →ₗ[ℚ] D) (P : IU1796.Presentation G Label.{u} D)
      (S : Submodule F (Completion D)), Form h G (cuts f) π → Presented h (cuts f) π P →
        Completes P S → ∀ j, Has M j → Excluded G F h P S (b j) := by
  have bad (j : J) (R : W.{u}) (q ε : ℚ) (m : ℕ) := sep j q m fun i y k =>
    estimate (b j) R (Selector.basis (l ⟨(m,k),i,y⟩)) ε
  filter_upwards [reads A l f rec,approximates.{u},decodes.{u},point_read.{u},stream_extent.{u,u},
    diagonalS fun j => (has (b j)).and (diagonal fun R => countably fun q =>
      countably fun ε => countably (bad j R q ε))]
    with M a app dec pr st dis G h F D _ _ π P S form pres cs j hj E _ _ ρ Q T g d ct emb
  obtain ⟨e,he,R,hr',read⟩ := emb
  obtain ⟨q,ε,m,heps,test⟩ := radii hr e he
  obtain ⟨hb,no⟩ := dis j hj
  obtain ⟨hd,_⟩ := cs.2.1
  let z (y : Selector.carrier h) : S := ⟨π y,hd _⟩
  have single (y : Selector.carrier h) :
      ∃ i : Trace M Label.{u}, G.holds ((estimate (b j) R y.val ε).piece i.val) ∧
        dist (Q.atLabel i) (e (z y)).val ≤ (ε : ℝ) := by
    obtain ⟨w,_,sw⟩ := ((st G).2 E Q).2 F T ct (e (z y))
    obtain ⟨hz,sz⟩ := pr G h D P _ π pres y
    exact app G _ hb _ hr' _ y.property _ heps h E ρ Q g d _ ⟨w,sw⟩ (read (z y) _ hz sz)
  apply no _ hr' q ε m G
  intro x hx k
  obtain ⟨y,eq,pos,ref⟩ := a G h D π form m k x hx
  choose i pick approx using fun t => single (y t)
  let u := ∑ t, z (y t)
  have nn : ‖u‖ = ‖∑ t, π (y t)‖ := by
    change ‖u.val‖ = _
    unfold u
    rw [Submodule.coe_sum,← Completion.norm_coe (∑ t, π (y t))]
    exact congrArg norm (map_sum (Completion.toCompl (α := D)) (fun t => π (y t)) _).symm
  have close : dist (∑ t, Q.atLabel (i t)) (e u).val ≤ ((m+2 : ℕ) : ℝ) * ε := by
    unfold u
    rw [map_sum,Submodule.coe_sum]
    exact sum_distance _ _ approx
  have see := dec G _ hb h E ρ Q g d _ q (fun t => estimate (b j) R (y t).val ε) i pick
  simp only [eq] at see
  obtain ⟨hd',_⟩ := ct.2.1
  have mem : (∑ t, Q.atLabel (i t)) ∈ T := T.sum_mem fun t _ => hd' _
  have test' := test u ⟨_,mem⟩ close
  rw [nn] at test'
  exact (Iff.intro (test'.1 ∘ pos) (ref ∘ test'.2)).trans see.symm

end IU1796.WordHost
