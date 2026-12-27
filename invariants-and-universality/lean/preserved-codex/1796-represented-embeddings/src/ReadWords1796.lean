import DenseWords1796

/-! A generic filter reads the actual lengths of rational words.
Finitely many of the read lengths always occur at a common point. -/
noncomputable section
namespace IU1796.WordHost
open Cardinal Filter IU1794.Extension FixedCardinal FixedCardinal.SectionHost IU1796.Selector
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {V : Field.{u}} {p : ℝ}

def Holds (G : Generic M C.{u}) (P : Point.{u} → Prop) := G.holds (truth P)

theorem Holds.both {P Q : Point.{u} → Prop} (h : Holds G P) (k : Holds G Q) :
    Holds G (fun z => P z ∧ Q z) :=
  G.mono (truth_both fun _ v w => ⟨v,w⟩) (G.meet h k)

theorem Holds.witness {P : Point.{u} → Prop} (h : Holds G P) : ∃ z, P z := by
  by_contra! no
  exact G.bot (G.mono (truth_le fun z x => (no z x).elim) h)

theorem Holds.mono {P Q : Point.{u} → Prop} (h : Holds G P) (k : ∀ z, P z → Q z) :
    Holds G Q := G.mono (truth_mono k) h

theorem decide_real (f : Point.{u} → ℝ) (hf : Stable f) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∃ r : ℝ, Holds G (fun z => f z = r) := by
  let b (r : ULift.{u} ℝ) := truth (fun z => f z = r.down)
  have cov : (⨆ r, b r) = ⊤ := by
    by_contra h
    obtain ⟨d,hd,u,r,t⟩ := hf _ (mt compl_eq_bot.mp h)
    have l : d ≤ ⨆ r, b r := le_iSup_of_le (ULift.up r) (le_truth t)
    exact hd (bot_unique ((le_inf l u).trans inf_compl_eq_bot.le))
  filter_upwards [(Truth.someS fun r => Truth.atom (b r)).yes cov] with M m G
  obtain ⟨r,_,v⟩ := m G
  exact ⟨r.down,v⟩

def cuts (f : Frame V p) : Selector.Row.{u} := fun x q => truth fun z => (q : ℝ) < f.N z x

theorem snapshot (f : Frame V p) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ h : Closed M,
      ∃ g : Seminorm ℚ (Selector.carrier h), midpoint p g ∧
      ∀ x : Selector.carrier h, Holds G (fun z => f.N z x.val = g x) := by
  filter_upwards [diagonalS fun x => decide_real _ (f.localValue x)] with M r G h
  choose a e using fun x : Selector.carrier h => r x.val x.property G
  let g := Seminorm.of (𝕜 := ℚ) a (fun x y => by
    obtain ⟨z,v,b,c⟩ := ((e (x+y)).both ((e x).both (e y))).witness
    rw [← v,← b,← c]
    exact map_add_le_add (f.N z) _ _) (fun q x => by
    obtain ⟨z,v,b⟩ := ((e (q • x)).both (e x)).witness
    rw [← v,← b]
    exact map_smul_eq_mul (f.N z) _ _)
  refine ⟨g,?_,e⟩
  intro x y
  obtain ⟨z,⟨v,b⟩,c,d⟩ := (((e ((1/2 : ℚ) • (x+y))).both
    (e ((1/2 : ℚ) • (x-y)))).both ((e x).both (e y))).witness
  change a _ ^ p + a _ ^ p ≤ (a x ^ p + a y ^ p) / 2
  rw [← v,← b,← c,← d]
  exact f.law z _ _

theorem cut_read {f : Frame V p} {x : Vec.{u}} {r : ℝ}
    (v : Holds G (fun z => f.N z x = r)) : Tracks G (cuts f x) r := by
  intro q
  constructor
  · intro t
    obtain ⟨z,b,c⟩ := (v.both t).witness
    exact b ▸ (show (q : ℝ) < f.N z x from c)
  · exact fun t => v.mono fun _ eq => t.trans_eq eq.symm

theorem word_code (f : Frame V p) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ h : Closed M,
      Has M (cuts f) ∧ Code h G p (cuts f) := by
  filter_upwards [snapshot f,has (cuts f)] with M m a G h
  obtain ⟨g,l,e⟩ := m G h
  exact ⟨a,g,l,fun x => cut_read (e x)⟩

theorem holds_length {f : Frame V p} {x : Vec.{u}} {r : ℝ}
    (v : Holds G (fun z => f.N z x = r)) (w : Free.{u})
    (e : x = words w) (i : Label.{u}) :
    G.holds (SectionHost.near V i w) ↔ r < (eps (levels i)).val := by
  subst x
  constructor
  · intro t
    have k : Holds G (fun z => ‖ev V z w.toAdd‖ < (eps (levels i)).val) := t
    obtain ⟨z,a,b⟩ := (v.both k).witness
    exact a.symm.trans_lt ((f.integral z w).trans_lt b)
  · exact fun t => v.mono fun z a => (f.integral z w).symm.trans_lt (a.trans_lt t)

end IU1796.WordHost
