import SpaceSelector1796

/-! Sets of triples in the same world as the scalar representatives.
The validity test excludes non-cuts even on the input side. -/
noncomputable section
namespace IU1796.Selector
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {F : Subfield ℝ}

def scalar (a : Cut.{u}) := nameOf (fun _ => a)
abbrev Test := Cut.{u} → Cut.{u} → Cut.{u} → C.{u}

def triples (b : Test.{u}) : W.{u} :=
  .sup (Σ _ : Cut.{u}, Σ _ : Cut.{u}, Cut.{u})
    (fun i => pair (pair (scalar i.1) (scalar i.2.1)) (scalar i.2.2))
    (fun i => proper i.1 ⊓ proper i.2.1 ⊓ proper i.2.2 ⊓ b i.1 i.2.1 i.2.2)

theorem triple_test (b : Test.{u}) (s t r : W.{u}) :
    Truth (mem (pair (pair s t) r) (triples b)) (fun M G =>
      ∃ a : Cut.{u}, Has M a ∧ ∃ c : Cut.{u}, Has M c ∧ ∃ d : Cut.{u}, Has M d ∧
        (((G.holds (proper a) ∧ G.holds (proper c)) ∧ G.holds (proper d)) ∧ G.holds (b a c d)) ∧
        (Same G s (scalar a) ∧ Same G t (scalar c)) ∧ Same G r (scalar d)) := by
  change Truth (⨆ i : Σ _ : Cut.{u}, Σ _ : Cut.{u}, Cut.{u},
    (proper i.1 ⊓ proper i.2.1 ⊓ proper i.2.2 ⊓ b i.1 i.2.1 i.2.2) ⊓
      beq (pair (pair s t) r) (pair (pair (scalar i.1) (scalar i.2.1)) (scalar i.2.2))) _
  simp only [iSup_sigma,canonicalPair_beq_eq]
  exact Truth.someS fun _ => Truth.someS fun _ => Truth.someS fun _ =>
    ((((Truth.atom _).and (Truth.atom _)).and (Truth.atom _)).and (Truth.atom _)).and
    (((Truth.atom _).and (Truth.atom _)).and (Truth.atom _))

def NamedRelation (h : Model G K fixedTheta) (sl : Slots M C.{u})
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (P : F → F → F → Prop) : Prop :=
  ∃ R : W.{u}, Own M R ∧ ∀ s t r : W.{u}, ∀ (hs : Own M s) (ht : Own M t) (hr : Own M r),
    In G (pair (pair s t) r) R ↔ ∃ x y z : F,
      P x y z ∧ value G s hs = repr h sl hf x ∧ value G t ht = repr h sl hf y ∧
        value G r hr = repr h sl hf z

def Matches (G : Generic M C.{u}) (b : Test.{u}) (P : F → F → F → Prop) : Prop :=
  ∀ {a c d : Cut.{u}} {x y z : F}, At G a x.val → At G c y.val → At G d z.val →
    (G.holds (b a c d) ↔ P x y z)

theorem realize_relation (b : Test.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ (h : Model G K fixedTheta) (sl : Slots M C.{u})
      (F : Subfield ℝ) (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (P : F → F → F → Prop),
      Matches G b P → NamedRelation h sl hf P := by
  have test := triple_test b
  unfold Truth at test
  filter_upwards [arithmetic.{u},own (triples b),diagonal fun s => diagonal fun t => diagonal (test s t),
    diagonalS fun a : Cut.{u} => has (fun _ : ℕ => a),
    diagonalS fun a : IU1796.Table C.{u} => has (a 0)]
    with M a o tr cn hd G h sl F hf P read
  have m := a G
  have owns (c : Cut.{u}) (hc : Has M c) : Own M (scalar c) := sl.2.1 _ (cn c hc)
  have eq (c : Cut.{u}) (x : F) (v : At G c x.val) :
      value G (scalar c) (owns c v.1) = repr h sl hf x := by
    refine cells_unique h sl ?_ (reads_repr h sl hf x)
    refine ⟨in_power G (fun _ => c),?_⟩
    change IU1796.Reads G (IU1796.read (nameOf (fun _ => c))) _
    rw [read_nameOf]
    exact fun _ => v.2
  have get (c : Cut.{u}) (hc : Has M c) (p : G.holds (proper c)) : ∃ x : F, At G c x.val := by
    obtain ⟨x,v⟩ := (m.valid _ hc).mp p
    exact ⟨⟨x,(hf _).mpr ⟨_,cn _ hc,fun _ => v⟩⟩,hc,v⟩
  have find (x : F) : ∃ c, At G c x.val := by
    obtain ⟨f,hf',v⟩ := (hf _).mp x.property
    exact ⟨_,hd _ hf',v 0⟩
  refine ⟨_,o,fun s t r hs ht hr => (tr _ hs _ ht _ hr G).trans ?_⟩
  constructor
  · rintro ⟨c,hc,d,hd',e,he,⟨⟨⟨pc,pd⟩,pe⟩,v⟩,⟨u,w⟩,k⟩
    obtain ⟨x,hx⟩ := get _ hc pc
    obtain ⟨y,hy⟩ := get _ hd' pd
    obtain ⟨z,hz⟩ := get _ he pe
    exact ⟨x,y,z,(read hx hy hz).mp v,(value_eq.mpr u).trans (eq _ _ hx),
      (value_eq.mpr w).trans (eq _ _ hy),(value_eq.mpr k).trans (eq _ _ hz)⟩
  · rintro ⟨x,y,z,v,u,w,k⟩
    obtain ⟨c,hc⟩ := find x
    obtain ⟨d,hd'⟩ := find y
    obtain ⟨e,he⟩ := find z
    have p {c : Cut.{u}} {x : ℝ} (t : At G c x) := (m.valid _ t.1).mpr ⟨x,t.2⟩
    exact ⟨c,hc.1,d,hd'.1,e,he.1,⟨⟨⟨p hc,p hd'⟩,p he⟩,(read hc hd' he).mpr v⟩,
      ⟨value_eq.mp (u.trans (eq _ _ hc).symm),value_eq.mp (w.trans (eq _ _ hd').symm)⟩,
      value_eq.mp (k.trans (eq _ _ he).symm)⟩

end IU1796.Selector
