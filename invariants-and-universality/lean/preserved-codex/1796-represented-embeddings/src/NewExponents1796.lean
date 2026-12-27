import NewVarieties1796

/-! A section presentation has an upward closed set of exponents above 2.
Its rational trace plus one endpoint flag decides membership at an
arbitrary new cut. This filters the list of additive packages only. -/
noncomputable section
namespace IU1796.Groups
open Filter IU1794.Extension FixedCardinal FixedCardinal.SectionHost
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}}

def Accept (A : WTests.{u}) (q : ℚ) : Prop := 2 < (q : ℝ) ∧ Presents q A

def exponentKey (A : WTests.{u}) : ULift.{u} (Set (Option ℚ)) :=
  ⟨fun
    | some q => Accept A q
    | none => ∃ x : ℝ, 2 < x ∧ Presents x A ∧ ∀ q : ℚ, Accept A q → x ≤ q⟩

def belowGap (S : Set (Option ℚ)) (r : ℚ) : Prop :=
  ∃ q : ℚ, some q ∉ S ∧ (r : ℝ) < q

def criterion (S : Set (Option ℚ)) (p : ℝ) : Prop :=
  (¬∃ q : ℚ, some q ∈ S ∧ (q : ℝ) < p) →
    none ∈ S ∧ ∀ r : ℚ, belowGap S r → (r : ℝ) < p

theorem criterion_iff (A : WTests.{u}) {p : ℝ} (hp : 2 < p) :
    criterion (exponentKey A).down p ↔ Presents p A := by
  constructor
  · intro c
    by_cases e : ∃ q : ℚ, Accept A q ∧ (q : ℝ) < p
    · obtain ⟨_,⟨hq,pq⟩,lt⟩ := e
      exact presents_mono hq lt.le pq
    obtain ⟨⟨x,hx,px,mn⟩,test⟩ := c e
    refine presents_mono hx ?_ px
    by_contra! lt
    obtain ⟨r,hr,rx⟩ := exists_rat_btwn lt
    obtain ⟨q,rq,qx⟩ := exists_rat_btwn rx
    exact (not_lt_of_ge hr.le) (test r ⟨q,fun h => (not_le_of_gt qx) (mn q h),rq⟩)
  · intro e no
    refine ⟨⟨p,hp,e,fun q hq => le_of_not_gt fun h => no ⟨q,hq,h⟩⟩,?_⟩
    rintro r ⟨q,hq,lt⟩
    exact lt.trans (lt_of_not_ge fun pq => hq ⟨hp.trans_le pq,presents_mono hp pq e⟩)

def exponentTest (f : IU1796.Table C.{u}) (A : WTests.{u}) : C.{u} :=
  let S := (exponentKey A).down
  (⨆ q : ℚ, Ground (some q ∈ S) C ⊓ f 0 q)ᶜ ⇨
    Ground (none ∈ S) C ⊓ (⨅ r : ℚ, Ground (belowGap S r) C ⇨ f 0 r)

theorem test_exponent (f : IU1796.Table C.{u}) (A : WTests.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ p : ℝ, 2 < p → IU1796.Reads G f (fun _ => p) →
      (G.holds (exponentTest f A) ↔ Presents p A) := by
  let S := (exponentKey A).down
  have t := (someCount fun q : ℚ =>
    (truth_ground (some q ∈ S)).and (Truth.atom (f 0 q))).neg.imp
    ((truth_ground (none ∈ S)).and (allCount fun r =>
      (truth_ground (belowGap S r)).imp (Truth.atom (f 0 r))))
  unfold Truth at t
  filter_upwards [t] with M m G p hp r
  rw [← criterion_iff A hp]
  refine (m G).trans ?_
  simp only [criterion,r 0,S]

theorem additive_low (h : GCH.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ p : ℝ, 2 < p → Low G (Presents p) := by
  have l (q : ℚ) :
      ∀ᶠ M in club, 2 < (q : ℝ) → ∀ G : Generic M C.{u}, Low G (Presents q) := by
    by_cases hq : 2 < (q : ℝ)
    · have b (A : WTests.{u}) (e : Presents q A) : Based A := by
        obtain ⟨V,_,rfl⟩ := e
        exact (ZeroQuot.base V).1
      exact (minimum h ((ground_and_named h).2.2.2.2.2.2 q hq) b).mono
        fun _ m _ G => low_of_minimum (m G)
    · exact Eventually.of_forall fun _ q => (hq q).elim
  filter_upwards [countably l] with M k G p hp
  obtain ⟨q,hq,lt⟩ := exists_rat_btwn hp
  exact low_mono (k q hq G) (fun _ => presents_mono hq lt.le)

theorem new_exponents (h : GCH.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ p : ℝ, RealIn G p → 2 < p →
      Minimum G (Presents p) := by
  filter_upwards [additive_low h,select_bound h exponentKey (profile_bound _),
    diagonalS fun f => (own (exponentTest f)).and (diagonal (test_exponent f))]
    with M l s t G p e hp
  obtain ⟨f,hf,r⟩ := e
  refine s G _ (t f hf).1 (fun A D eq => by unfold exponentTest; rw [eq]) _ ?_ (l G p hp)
  intro A ha
  rw [(t f hf).2 _ ha G p hp r]
  exact ⟨fun g => ⟨by obtain ⟨V,_,rfl⟩ := g; exact ZeroQuot.base V,g⟩,And.right⟩

end IU1796.Groups
