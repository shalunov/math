import EmbeddedLists1796

/-! Choose rational approximants by Boolean partitions. The fallback
branch only serves to make the ground partition total. -/
noncomputable section
namespace IU1796.WordHost
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Selector
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}}

abbrev Choice := Index C.{u} Label.{u}

theorem total_choice (f : Label.{u} → C.{u}) :
    ∃ p : Choice.{u}, ∀ i, p.piece i ⊓ (⨆ j, f j) ≤ f i := by
  let a (i) := f i ⊔ (⨆ j, f j)ᶜ
  have cov : (⨆ i, a i) = ⊤ := by
    have s : (⨆ i, f i) ≤ ⨆ i, a i := iSup_mono fun _ => le_sup_left
    have t : (⨆ i, f i)ᶜ ≤ ⨆ i, a i := le_iSup_of_le (addr.symm 0) le_sup_right
    exact top_unique (sup_compl_eq_top.ge.trans (sup_le s t))
  obtain ⟨p,le⟩ := refine_cover a cov
  refine ⟨p,fun i => (inf_le_inf_right _ (le i)).trans ?_⟩
  unfold a
  rw [inf_sup_right,compl_inf_eq_bot,sup_bot_eq]
  exact inf_le_left

def chooseLabel (f : Label.{u} → C.{u}) : Choice.{u} := (total_choice f).choose

theorem choose_read : ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ f : Label.{u} → C.{u},
    Has M f → (∃ i, G.holds (f i)) →
      ∃ i : Trace M Label.{u}, G.holds ((chooseLabel f).piece i.val) ∧ G.holds (f i.val) := by
  filter_upwards [diagonalS fun f => (Truth.someS fun i =>
    Truth.atom ((chooseLabel f).piece i)).yes (chooseLabel f).total] with M pick G f hf e
  obtain ⟨j,g⟩ := e
  obtain ⟨i,hi,v⟩ := pick _ hf G
  exact ⟨⟨i,hi⟩,v,G.mono ((total_choice f).choose_spec i)
    (G.meet v (G.mono (le_iSup f j) g))⟩

def pointTable (x : Vec.{u}) : Selector.Seq.{u} := fun i => Ground (addr.symm x = i.2) C
def pointName (x : Vec.{u}) := collect (pointTable x)

theorem point_read :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ h : Selector.Closed M,
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℚ E]
        (P : IU1796.Presentation G Label.{u} E) (a : Selector.Row.{u})
        (π : Selector.carrier h →ₗ[ℚ] E), Presented h a π P →
        ∀ x : Selector.carrier h, Own M (pointName x.val) ∧
          StreamPoint P (π x) (pointName x.val) := by
  have t (x : Vec.{u}) (j : Label.{u}) := truth_ground (B := C.{u}) (addr.symm x = j)
  unfold Truth at t
  filter_upwards [input_iff.{u,u},diagonalS fun x => (own (pointName x)).and
    ((has (pointTable x)).and (diagonalS (t x)))] with M v b G h E _ _ P a π p x
  obtain ⟨o,k,r⟩ := b _ x.property
  let i := (labels h).symm x
  refine ⟨o,(v G E P _ _).mpr ⟨fun _ => i,⟨_,k,reflexive _ _,fun n j =>
    (r _ j.property G).trans (Subtype.val_inj (a := i) (b := j))⟩,?_⟩⟩
  have e : P.d i = π x := by rw [p.1]; exact congrArg π ((labels h).apply_symm_apply _)
  simp only [Function.comp_def,IU1796.Presentation.atLabel,e]
  exact tendsto_const_nhds

def closeTo (a : Selector.Row.{u}) (q : ℚ) (i : Label.{u}) (g : Selector.Seq.{u}) :=
  ⨆ N : ℕ, ⨅ n : ℕ, Ground (N ≤ n) C ⇨
    ⨅ j, entry g n j ⇨ (a (addr i - addr j) q)ᶜ

def possible (a : Selector.Row.{u}) (R : W.{u}) (x : Vec.{u}) (q : ℚ) (i : Label.{u}) :=
  ⨆ g, mem (pair (pointName x) (collect g)) R ⊓ closeTo a q i g

def estimate (a : Selector.Row.{u}) (R : W.{u}) (x : Vec.{u}) (q : ℚ) :=
  chooseLabel (possible a R x q)

theorem possible_read (a : Selector.Row.{u}) (R : W.{u}) (x : Vec.{u}) (q : ℚ) (i : Label.{u}) :
    Truth (possible a R x q i) (fun M G => ∃ g : Selector.Seq.{u}, Has M g ∧
      In G (pair (pointName x) (collect g)) R ∧
      ∃ N, ∀ n ≥ N, ∀ j, Has M j → G.holds (entry g n j) →
        ¬G.holds (a (addr i - addr j) q)) :=
  Truth.someS fun g => (Truth.atom _).and (someCount fun N : ℕ => allCount fun n : ℕ =>
    (truth_ground (N ≤ n)).imp (Truth.allS fun j =>
      (Truth.atom (entry g n j)).imp (Truth.atom (a (addr i - addr j) q)).neg))

end IU1796.WordHost
