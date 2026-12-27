import ChangeLabels1796

/-! A graph on representatives, testing rational bounds on one norm
row. Its second coordinate is checked for totality and uniqueness. -/
noncomputable section
namespace IU1796.Selector
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal.SectionHost UniformSpace
universe u v
variable {M : Hull.{u}} {G : Generic M C.{u}}

abbrev Seq := IU1796.Row.{u} → C.{u}
abbrev Series (M : Hull.{u}) := ℕ → Trace M Label.{u}
def entry (f : Seq.{u}) (n : ℕ) (i : Label.{u}) := f (⟨n⟩,i)
def denotes (G : Generic M C.{u}) (f : Seq.{u}) (x : Series M) : Prop :=
  ∀ n, ∀ i : Trace M Label.{u}, G.holds (entry f n i.val) ↔ x n = i
def totalSeq (g : Seq.{u}) :=
  ⨅ n : ℕ, ⨆ i, entry g n i ⊓ ⨅ j, entry g n j ⇨ Ground (i = j) C
def testDist (a : Row.{u}) (f g : Seq.{u}) (q : ℚ) (n : ℕ) :=
  ⨅ i, ⨅ j, (entry f n i ⊓ entry g n j) ⇨ (a (basis i - addr j) q)ᶜ

def closeValue (a : Row.{u}) (f g : Seq.{u}) :=
  totalSeq g ⊓ (⨅ q : ℚ, Ground (0 < (q : ℝ)) C ⇨
    ⨆ N : ℕ, ⨅ n : ℕ, Ground (N ≤ n) C ⇨ testDist a f g q n)

def near (G : Generic M C.{u}) (a : Row.{u}) (x y : Series M) : Prop :=
  ∀ q : ℚ, 0 < (q : ℝ) → ∃ N, ∀ n ≥ N, ¬ G.holds (a (basis (x n).val - addr (y n).val) q)

theorem total_read (g : Seq.{u}) :
    Truth (totalSeq g) (fun _ G => ∃ y, denotes G g y) := by
  have t := allCount fun n : ℕ => Truth.someS fun i =>
    (Truth.atom (entry g n i)).and (Truth.allS fun j =>
      (Truth.atom (entry g n j)).imp (truth_ground (i = j)))
  unfold Truth at *
  filter_upwards [t] with M h G
  apply (h G).trans
  constructor
  · intro w
    choose y hy hy' using w
    refine ⟨fun n => ⟨y n,hy n⟩,fun n i => ⟨fun p =>
      Subtype.ext ((hy' n).2 _ i.property p),?_⟩⟩
    intro e
    exact e ▸ (show G.holds (entry g n (y n)) from (hy' n).1)
  · rintro ⟨y,hy⟩ n
    exact ⟨_,(y n).property,(hy n _).mpr rfl,
      fun i hi p => congrArg Subtype.val ((hy n ⟨i,hi⟩).mp p)⟩

theorem close_read (a : Row.{u}) (f g : Seq.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ x, denotes G f x →
      (G.holds (closeValue a f g) ↔ ∃ y, denotes G g y ∧ near G a x y) := by
  have test (q : ℚ) (n : ℕ) := Truth.allS fun i => Truth.allS fun j =>
    ((Truth.atom (entry f n i)).and (Truth.atom (entry g n j))).imp
      (Truth.atom (a (basis i - addr j) q)).neg
  have t := (total_read g).and (allCount fun q : ℚ =>
    (truth_ground (0 < (q : ℝ))).imp (someCount fun N : ℕ =>
      allCount fun n : ℕ => (truth_ground (N ≤ n)).imp (test q n)))
  unfold Truth at t
  filter_upwards [t] with M m G x hx
  apply (m G).trans
  constructor
  · rintro ⟨⟨y,hy⟩,h⟩
    refine ⟨y,hy,fun q hq => ?_⟩
    obtain ⟨N,k⟩ := h q hq
    exact ⟨N,fun n hn => k n hn _ (x n).property _ (y n).property
      ⟨(hx n _).mpr rfl,(hy n _).mpr rfl⟩⟩
  · rintro ⟨y,hy,h⟩
    refine ⟨⟨y,hy⟩,fun q hq => ?_⟩
    obtain ⟨N,k⟩ := h q hq
    refine ⟨N,fun n hn i hi j hj p => ?_⟩
    have u := k n hn
    rw [(hx n ⟨i,hi⟩).mp p.1,(hy n ⟨j,hj⟩).mp p.2] at u
    exact u

def closeGraph (a : Row.{u}) : W.{u} :=
  .sup (Σ _ : Seq.{u}, Seq.{u}) (fun t => pair (collect t.1) (collect t.2))
    (fun t => closeValue a t.1 t.2)

theorem graph_test (a : Row.{u}) (z w : W.{u}) :
    Truth (mem (pair z w) (closeGraph a))
      (fun M G => ∃ f : Seq.{u}, Has M f ∧ ∃ g : Seq.{u}, Has M g ∧
        G.holds (closeValue a f g) ∧ Same G z (collect f) ∧ Same G w (collect g)) := by
  change Truth (⨆ i : Σ _ : Seq.{u}, Seq.{u}, closeValue a i.1 i.2 ⊓
    beq (pair z w) (pair (collect i.1) (collect i.2))) _
  simp only [iSup_sigma,canonicalPair_beq_eq]
  exact Truth.someS fun f => Truth.someS fun g =>
    (Truth.atom _).and ((Truth.atom _).and (Truth.atom _))

def Input (G : Generic M C.{u}) (z : W.{u}) (x : Series M) : Prop :=
  ∃ f : Seq.{u}, Has M f ∧ Same G z (collect f) ∧ denotes G f x

theorem input_iff :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ (D : Type v)
      [NormedAddCommGroup D] [NormedSpace ℚ D] (P : IU1796.Presentation G Label.{u} D)
      (x : Completion D) (z : W.{u}),
      StreamPoint P x z ↔ ∃ r, Input G z r ∧ Tendsto (P.atLabel ∘ r) atTop (𝓝 x) := by
  filter_upwards [product_slots NatU.{u} Label.{u},countably fun n : ℕ => has (ULift.up.{u} n)]
    with M prod nums G D _ _ P x z
  constructor
  · rintro ⟨r,f,hf,k,a,h⟩
    refine ⟨r,⟨f,hf,k,fun n i => ?_⟩,h⟩
    rw [← Subtype.val_inj]
    exact a ⟨(⟨n⟩,i.val),(prod _ _).mpr ⟨nums n,i.property⟩⟩
  · rintro ⟨r,⟨f,hf,k,a⟩,h⟩
    refine ⟨r,f,hf,k,fun i => ?_,h⟩
    exact (a i.val.1.down ⟨i.val.2,((prod _ _).mp i.property).2⟩).trans Subtype.val_inj.symm

theorem graph_iff :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ a : Row.{u}, Has M a →
    Own M (closeGraph a) ∧ ∀ z w, Own M z → Own M w → ∀ x, Input G z x →
      (In G (pair z w) (closeGraph a) ↔ ∃ y, Input G w y ∧ near G a x y) := by
  have t := graph_test.{u}
  unfold Truth at t
  filter_upwards [diagonalS fun a : Row.{u} =>
    ((own (closeGraph a)).and (diagonal fun z => diagonal (t a z))).and
      (diagonalS fun f => diagonalS (close_read a f))]
    with M m G a ha
  obtain ⟨⟨o,k⟩,c⟩ := m _ ha
  refine ⟨o,fun z w hz hw x e => ?_⟩
  obtain ⟨d,hd,u,b⟩ := e
  apply (k _ hz _ hw G).trans
  constructor
  · rintro ⟨f,hf,g,hg,v,s,r⟩
    have den : denotes G f x := by
      intro n i
      rw [← b,entry,entry,← collect_at f _,← collect_at d _]
      have eq := s.symm.trans u
      exact ⟨fun p => In.move p (reflexive _ _) eq,fun p => In.move p (reflexive _ _) eq.symm⟩
    obtain ⟨y,h,e'⟩ := (c _ hf _ hg G x den).mp v
    exact ⟨_,⟨g,hg,r,h⟩,e'⟩
  · rintro ⟨y,⟨g,hg,r,q⟩,e'⟩
    exact ⟨_,hd,_,hg,(c _ hd _ hg G x b).mpr ⟨y,q,e'⟩,u,r⟩

end IU1796.Selector
