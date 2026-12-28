import SharpOrdinalNameBound
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

def sharpPowerStep (V : ZFCModel.{0}) (U W : V.obj) : Prop := W = V.power U

theorem sharp_power_step_definable (V : ZFCModel.{0}) (i j : Nat) :
    V.D (fun s => sharpPowerStep V (s i) (s j)) := by
  have h : V.D (fun s => ∀ x, V.mem x (s j) ↔ V.sub x (s i)) := by
    apply D.every
    exact (D.atom V 0 (j+1)).iff (D.sub V 0 (i+1))
  apply D.congr h
  intro s
  exact ⟨fun t => V.laws.ext _ _ fun x => (t x).trans (V.laws.power_spec _ _).symm,
    fun t x => t ▸ V.laws.power_spec _ _⟩

theorem sharp_ground_cumulative_exists {a : V.obj} (oa : V.Ordinal a) :
    ∃ F, relativeHistory V (sharpPowerStep V) a F :=
  relative_history_with_parameter V.empty (Op := fun _ => sharpPowerStep V) (fun _ i j => sharp_power_step_definable V i j)
    (fun _ _ _ h k => h.trans k.symm) (fun z => ⟨V.power z,rfl⟩) oa

theorem sharp_succ_ordinal {a : V.obj} (oa : V.Ordinal a) : V.Ordinal (V.succ a) := by
  constructor
  · intro x hx y hy
    apply (V.mem_succ _ _).mpr
    rcases (V.mem_succ _ _).mp hx with xa|rfl
    · exact .inl (oa.1 _ xa _ hy)
    · exact .inl hy
  constructor
  · intro i hi
    rcases (V.mem_succ _ _).mp hi with e|rfl
    · exact oa.2.1 _ e
    · exact oa.1
  · intro x y hx hy
    rcases (V.mem_succ _ _).mp hx with e|rfl
    · rcases (V.mem_succ _ _).mp hy with g|rfl
      · exact oa.2.2 _ _ e g
      · exact .inr (.inl e)
    · rcases (V.mem_succ _ _).mp hy with g|rfl
      · exact .inr (.inr g)
      · exact .inl rfl

private def goodStage (V : ZFCModel.{0}) (F i : V.obj) : Prop :=
  ∀ x, V.atPair F i x → V.isTrans x ∧
    (∀ b y, V.mem b i → V.atPair F b y → V.sub y x)

theorem sharp_cumulative_good {a F : V.obj} (oa : V.Ordinal a)
    (hf : relativeHistory V (sharpPowerStep V) a F) :
    ∀ i x, V.atPair F i x → V.isTrans x ∧
      (∀ b y, V.mem b i → V.atPair F b y → V.sub y x) := by
  obtain ⟨_,Ran,rfl,m,rule⟩ := hf
  have os := sharp_succ_ordinal oa
  obtain ⟨B,hB⟩ := V.cut (V.succ a) (V.env F)
    (fun s => ¬ goodStage V (s 1) (s 0))
    (by unfold goodStage Sets.isTrans Sets.sub; int16410)
  change ∀ i, V.mem i B ↔ V.mem i (V.succ a) ∧ ¬ goodStage V F i at hB
  intro i x e
  apply Classical.byContradiction
  intro bad
  have ib := (hB _).mpr ⟨(pair_domain m e).1,fun hg => bad (hg _ e)⟩
  obtain ⟨n,hn,min⟩ := V.laws.foundation B (nonempty_set ib)
  obtain ⟨hnA,fail⟩ := (hB n).mp hn
  have good (i : V.obj) (h : V.mem i n) : goodStage V F i :=
    Classical.byContradiction fun no => min i h ((hB _).mpr ⟨os.1 _ hnA _ h,no⟩)
  apply fail
  intro z ez
  have rr := rule _ _ ez
  by_cases succ : ∃ b, V.mem b n ∧ n = V.succ b
  · obtain ⟨b,hb,be⟩ := succ
    have hbA := os.1 _ hnA _ hb
    have pred := (m.2 _ hbA).2
    have zE := rr.1 _ _ hb be pred
    change z = V.power (V.app F b) at zE
    obtain ⟨trans,inc⟩ := good b hb _ pred
    subst z
    constructor
    · intro y hy x hx
      have sub := (V.laws.power_spec _ _).mp hy
      exact (V.laws.power_spec _ _).mpr (trans x (sub x hx))
    · intro i y hi ey
      have su : V.sub y (V.app F b) := by
        rcases (V.mem_succ _ _).mp (be ▸ hi) with ii|rfl
        · exact inc i y ii ey
        · have eq := (map_at m ey).symm
          exact eq ▸ fun _ h => h
      exact fun q hq => (V.laws.power_spec _ _).mpr (trans _ (su q hq))
  · have ss := rr.2 succ
    constructor
    · intro y hy x hx
      obtain ⟨b,v,hb,ev,hyv⟩ := (ss y).mp hy
      have hv := (good _ hb _ ev).1
      exact (ss x).mpr ⟨b,v,hb,ev,hv _ hyv _ hx⟩
    · intro b y hb ey x hx
      exact (ss x).mpr ⟨b,y,hb,ey,hx⟩

/-- Internal cumulative stages have a unique exact value at a common
ordinal, independently of how many later stages the histories contain. -/
theorem sharp_ground_cumulative_unique {a x y : V.obj}
    (oa : V.Ordinal a) (hx : relativeLast V (sharpPowerStep V) a x)
    (hy : relativeLast V (sharpPowerStep V) a y) : x = y :=
  relative_last_unique oa (fun _ _ _ h k => h.trans k.symm) hx hy

end IU13B2.Dyadic.InternalTree.Loom
