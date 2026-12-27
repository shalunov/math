import PartitionLabels1796

noncomputable section
namespace IU1796.WordHost
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension UniformSpace
open FixedCardinal FixedCardinal.SectionHost IU1796.Selector
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}}

def Approximates (G : Generic M C.{u}) : Prop :=
  ∀ b : Selector.Row.{u}, Has M b → ∀ R : W.{u}, Own M R → ∀ x : Vec.{u}, Has M x →
    ∀ q : ℚ, 0 < (q : ℝ) → ∀ (h : Selector.Closed M) (E : Type u)
      [NormedAddCommGroup E] [NormedSpace ℚ E] (π : Selector.carrier h →ₗ[ℚ] E)
      (Q : IU1796.Presentation G Label.{u} E), Form h G b π → Presented h b π Q →
    ∀ y : Completion E, (∃ w, StreamPoint Q y w) →
      (∀ w, Own M w → (In G (pair (pointName x) w) R ↔ StreamPoint Q y w)) →
        ∃ i : Trace M Label.{u}, G.holds ((estimate b R x q).piece i.val) ∧
          dist (Q.atLabel i) y ≤ q

theorem approximates : ∀ᶠ M in club, ∀ G : Generic M C.{u}, Approximates G := by
  have t := @possible_read.{u}
  unfold Truth at t
  filter_upwards [choose_read.{u},input_iff.{u,u},diagonalS fun b => diagonal fun R =>
    diagonalS fun x => countably fun q => (has (possible b R x q)).and
    (diagonalS (t b R x q)),diagonalS fun g : Selector.Seq.{u} => own (collect g)]
    with M c v s o G b hb R hr x hx q hq h E _ _ π Q f p y e r
  have track (i j : Trace M Label.{u}) :
      G.holds (b (addr i.val - addr j.val) q) ↔
      (q : ℝ) < dist (Q.atLabel i) (Q.atLabel j) := by
    rw [IU1796.Presentation.atLabel,IU1796.Presentation.atLabel,dist_eq_norm,
      ← Completion.coe_sub,Completion.norm_coe,p.1,p.1,← map_sub π]
    exact f.2 (labels h i - labels h j) q
  obtain ⟨a,k⟩ := s _ hb _ hr _ hx q
  have non : ∃ i, G.holds (possible b R x q i) := by
    obtain ⟨w,w'⟩ := e
    obtain ⟨u,⟨g,hg,_,d⟩,lim⟩ := (v G E Q _ _).mp w'
    have g' := (v G E Q y (collect g)).mpr ⟨u,⟨g,hg,reflexive _ _,d⟩,lim⟩
    obtain ⟨N,N'⟩ := Metric.cauchySeq_iff.mp lim.cauchySeq _ hq
    refine ⟨_,(k _ (u N).property G).mpr ⟨g,hg,(r _ (o _ hg)).mpr g',N,?_⟩⟩
    intro n hn j hj l
    have z := (d n ⟨j,hj⟩).mp l
    exact (mt (track (u N) ⟨j,hj⟩).mp (by rw [← z]; exact not_lt.mpr (N' N le_rfl n hn).le))
  obtain ⟨i,ip,iv⟩ := c G _ a non
  obtain ⟨g,hg,u,N,N'⟩ := (k _ i.property G).mp iv
  obtain ⟨w,e',lim⟩ := (v G E Q y (collect g)).mp ((r _ (o _ hg)).mp u)
  have d := denotes_of e' (reflexive _ _)
  refine ⟨i,ip,le_of_tendsto ((tendsto_const_nhds (x := Q.atLabel i)).dist lim) ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  exact not_lt.mp (mt (track _ _).mpr (N' n hn _ (w n).property ((d n _).mpr rfl)))

end IU1796.WordHost
