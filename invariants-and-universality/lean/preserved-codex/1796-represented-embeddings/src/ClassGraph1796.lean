import ChosenFrame1796

/-! A class maps to all and only its convergent stream representatives.
Both coordinates of the graph are names over the original algebra. -/
noncomputable section
namespace IU1796.WordHost
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Selector IU1796.Groups
open ZeroQuot UniformSpace
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {V : Field.{u}}

def link (a : Selector.Row.{u}) (w : Free.{u}) (g : Selector.Seq.{u}) :=
  totalSeq g ⊓ ⨅ q : ℚ, Ground (0 < (q : ℝ)) C ⇨ ⨆ N : ℕ, ⨅ n : ℕ, Ground (N ≤ n) C ⇨
    ⨅ j, entry g n j ⇨ (a (words w - addr j) q)ᶜ

def convergesTo (G : Generic M C.{u}) (a : Selector.Row.{u}) (w : Free.{u}) (y : Series M) :=
  ∀ q : ℚ, 0 < (q : ℝ) → ∃ N, ∀ n ≥ N, ¬G.holds (a (words w - addr (y n).val) q)

theorem link_read (a : Selector.Row.{u}) (w : Free.{u}) (g : Selector.Seq.{u}) :
    Truth (link a w g) (fun _ G => ∃ y, denotes G g y ∧ convergesTo G a w y) := by
  have c := (total_read g).and (allCount fun q : ℚ =>
    (truth_ground (0 < (q : ℝ))).imp (someCount fun N : ℕ => allCount fun n : ℕ =>
      (truth_ground (N ≤ n)).imp (Truth.allS fun j =>
        (Truth.atom (entry g n j)).imp (Truth.atom (a (words w - addr j) q)).neg)))
  unfold Truth at *
  filter_upwards [c] with M t G
  apply (t G).trans
  constructor
  · rintro ⟨⟨y,d⟩,k⟩
    refine ⟨y,d,fun q hq => ?_⟩
    obtain ⟨N,b⟩ := k q hq
    exact ⟨N,fun n hn => b n hn _ (y n).property ((d n _).mpr rfl)⟩
  · rintro ⟨y,d,k⟩
    refine ⟨⟨y,d⟩,fun q hq => ?_⟩
    obtain ⟨N,b⟩ := k q hq
    refine ⟨N,fun n hn j hj e => ?_⟩
    have l := b n hn
    rw [(d n ⟨j,hj⟩).mp e] at l
    exact l

def classGraph (V : Field.{u}) (a : Selector.Row.{u}) : W.{u} :=
  .sup (Σ _ : Free.{u}, Selector.Seq.{u}) (fun i => pair (cls V i.1) (collect i.2))
    (fun i => link a i.1 i.2)

theorem graph_read (V : Field.{u}) (a : Selector.Row.{u}) (x z : W.{u}) :
    Truth (mem (pair x z) (classGraph V a)) (fun M G =>
      ∃ w, Has M w ∧ Same G x (cls V w) ∧ ∃ y, Input G z y ∧ convergesTo G a w y) := by
  change Truth (⨆ i : Σ _ : Free.{u}, Selector.Seq.{u}, link a i.1 i.2 ⊓
    beq (pair x z) (pair (cls V i.1) (collect i.2))) _
  simp only [iSup_sigma,canonicalPair_beq_eq]
  have t := Truth.someS fun w => Truth.someS fun g => (link_read a w g).and
    ((Truth.atom (beq x (cls V w))).and (Truth.atom (beq z (collect g))))
  unfold Truth at *
  filter_upwards [t] with M m G
  apply (m G).trans
  constructor
  · rintro ⟨w,hw,g,hg,⟨y,d,b⟩,s,e⟩
    exact ⟨w,hw,s,y,⟨g,hg,e,d⟩,b⟩
  · rintro ⟨w,hw,s,y,⟨g,hg,e,d⟩,b⟩
    exact ⟨w,hw,g,hg,⟨y,d,b⟩,s,e⟩

variable {h : Selector.Closed M} {k : ClosedWords M} {E : Type u} [NormedAddCommGroup E]
  [NormedSpace ℚ E] {π : Selector.carrier h →ₗ[ℚ] E} {a : Selector.Row.{u}}
  {P : IU1796.Presentation G Label.{u} E}

theorem reads_image (f : Form h G a π) (p : Presented h a π P)
    (k : ClosedWords M) (w : Free.{u}) (hw : Has M w) (y : Series M) :
    convergesTo G a w y ↔
      Tendsto (P.atLabel ∘ y) atTop (𝓝 (π (liftWord k w hw) : Completion E)) := by
  let b : Completion E := π (liftWord k w hw)
  have test (i : Trace M Label.{u}) (q : ℚ) :
      G.holds (a (words w - addr i.val) q) ↔ (q : ℝ) < dist b (P.atLabel i) := by
    dsimp only [b,IU1796.Presentation.atLabel]
    rw [dist_eq_norm,← Completion.coe_sub,Completion.norm_coe,p.1,← map_sub]
    exact f.2 (liftWord k w hw - labels h i) q
  have c : Tendsto (fun _ : ℕ => b) atTop (𝓝 b) := tendsto_const_nhds
  exact (show convergesTo G a w y ↔ ∀ q : ℚ, 0 < (q : ℝ) →
    ∃ N, ∀ n ≥ N, dist b ((P.atLabel ∘ y) n) ≤ q by
      simp only [convergesTo,test,not_lt,Function.comp_apply]).trans (approx_iff c)

end IU1796.WordHost
