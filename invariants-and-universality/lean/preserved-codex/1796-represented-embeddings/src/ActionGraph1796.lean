import OrdinarySelectors1796

/-! A uniform graph reader for relations on one scalar and three
completion points. The representatives may all be independently changed. -/
noncomputable section
namespace IU1796.Selector
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost UniformSpace
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {F : Subfield ℝ}

abbrev Four := Cut.{u} → Seq.{u} → Seq.{u} → Seq.{u} → C.{u}
def tuple (s t v w : W.{u}) := pair (pair s t) (pair v w)
def graph4 (b : Four.{u}) : W.{u} :=
  .sup (Σ _ : Cut.{u}, Σ _ : Seq.{u}, Σ _ : Seq.{u}, Seq.{u})
    (fun i => tuple (scalar i.1) (collect i.2.1) (collect i.2.2.1) (collect i.2.2.2))
    (fun i => b i.1 i.2.1 i.2.2.1 i.2.2.2)

theorem read4 (b : Four.{u}) (s t v w : W.{u}) :
    Truth (mem (tuple s t v w) (graph4 b)) (fun M G =>
      ∃ e : Cut.{u}, Has M e ∧ ∃ f : Seq.{u}, Has M f ∧ ∃ g : Seq.{u}, Has M g ∧
      ∃ k : Seq.{u}, Has M k ∧ G.holds (b e f g k) ∧
      (Same G s (scalar e) ∧ Same G t (collect f)) ∧
      (Same G v (collect g) ∧ Same G w (collect k))) := by
  change Truth (⨆ i : Σ _ : Cut.{u}, Σ _ : Seq.{u}, Σ _ : Seq.{u}, Seq.{u},
    b i.1 i.2.1 i.2.2.1 i.2.2.2 ⊓ beq (tuple s t v w)
      (tuple (scalar i.1) (collect i.2.1) (collect i.2.2.1) (collect i.2.2.2))) _
  simp only [tuple,iSup_sigma,canonicalPair_beq_eq]
  exact Truth.someS fun _ => Truth.someS fun _ => Truth.someS fun _ => Truth.someS fun _ =>
    (Truth.atom _).and (((Truth.atom _).and (Truth.atom _)).and
      ((Truth.atom _).and (Truth.atom _)))

theorem denotes_of {x : Series M} {w : W.{u}} {f : Seq.{u}}
    (a : Input G w x) (s : Same G w (collect f)) : denotes G f x := by
  obtain ⟨d,_,u,b⟩ := a
  intro n i
  rw [← b,entry,entry,← collect_at f _,← collect_at d _]
  have eq := s.symm.trans u
  exact ⟨fun p => In.move p (reflexive _ _) eq,fun p => In.move p (reflexive _ _) eq.symm⟩

def FourRead (G : Generic M C.{u}) (R : W.{u}) (b : Four.{u}) : Prop :=
  Own M R ∧ ∀ (h : Model G K fixedTheta) (sl : Slots M C.{u})
    (F : Subfield ℝ) (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (a : F) (x y z : Series M)
    (s t v w : W.{u}) (hs : Own M s), Own M t → Own M v → Own M w →
    value G s hs = repr h sl hf a → Input G t x → Input G v y → Input G w z →
    ∀ P : Prop, (∀ e f g k, At G e a.val → Has M f → Has M g → Has M k →
      denotes G f x → denotes G g y → denotes G k z → (G.holds (b e f g k) ↔ P)) →
    (In G (tuple s t v w) R ↔ P)

theorem four_read :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ b : Four.{u}, Has M b → FourRead G (graph4 b) b := by
  have test := read4.{u}
  unfold Truth at test
  filter_upwards [diagonalS fun b => (own (graph4 b)).and
    (diagonal fun s => diagonal fun t => diagonal fun v => diagonal (test b s t v)),
    diagonalS fun a : Cut.{u} => has (fun _ : ℕ => a),
    diagonalS fun a : IU1796.Table C.{u} => has (a 0)]
    with M tr cn hd G b hb
  refine ⟨(tr _ hb).1,?_⟩
  intro h sl F hf a x y z s t v w hs ht hv hw ha hx hy hz P test'
  have ok (e : Cut.{u}) (he : Has M e) : Same G s (scalar e) ↔ Tracks G e a.val := by
    have own' : Own M (scalar e) := sl.2.1 _ (cn e he)
    have eq : Same G s (scalar e) ↔ value G s hs = value G (scalar e) own' := value_eq.symm
    rw [eq,ha]
    constructor
    · intro l
      have cells := reads_repr h sl hf a
      rw [l] at cells
      have k := cells.2
      change IU1796.Reads G (IU1796.read (nameOf (fun _ => e))) _ at k
      rw [read_nameOf] at k
      exact k 0
    · intro l
      refine cells_unique h sl (reads_repr h sl hf a) ⟨in_power G (fun _ => e),?_⟩
      change IU1796.Reads G (IU1796.read (nameOf (fun _ => e))) _
      rw [read_nameOf]
      exact fun _ => l
  apply ((tr _ hb).2 _ hs _ ht _ hv _ hw G).trans
  constructor
  · rintro ⟨e,he,f,hf',g,hg,k,hk,m,⟨se,sf⟩,sg,sk⟩
    exact (test' e f g k ⟨he,(ok _ he).mp se⟩ hf' hg hk
      (denotes_of hx sf) (denotes_of hy sg) (denotes_of hz sk)).mp m
  · intro p
    obtain ⟨d,hD,kd⟩ := (hf _).mp a.property
    obtain ⟨f,hf',sf,q⟩ := hx
    obtain ⟨g,hg,sg,r⟩ := hy
    obtain ⟨k,hk,sk,l⟩ := hz
    exact ⟨_,hd _ hD,f,hf',g,hg,k,hk,(test' _ _ _ _ ⟨hd _ hD,kd 0⟩ hf' hg hk q r l).mpr p,
      ⟨(ok _ (hd _ hD)).mpr (kd 0),sf⟩,sg,sk⟩

end IU1796.Selector
