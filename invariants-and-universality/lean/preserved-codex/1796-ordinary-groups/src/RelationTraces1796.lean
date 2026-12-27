import SupportedMaps1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

abbrev RelName := W.{u} → W.{u} → C.{u}
def front (F : W.{u}) : RelName.{u} := fun x y => mem (pair x y) F
def back (F : W.{u}) : RelName.{u} := fun x y => mem (pair y x) F
def along (Y : W.{u}) (R : RelName.{u}) (V x : W.{u}) :=
  ⨅ y, mem y Y ⊓ R x y ⇨ mem y V

def Relations (G : Generic M C.{u}) :=
  (∀ F, Own M F → Own M (front F) ∧ Own M (back F)) ∧
  ∀ X, Own M X → ∀ Y, Own M Y → ∀ R, Own M R → ∀ V, Own M V →
    Own M (Internal.cut X (along Y R V)) ∧ ∀ x, Own M x →
      (G.holds (along Y R V x) ↔ ∀ y, Own M y → In G y Y ∧ G.holds (R x y) → In G y V)

theorem relations : ∀ᶠ M in club, ∀ G : Generic M C.{u}, Relations G := by
  have t (Y : W.{u}) (R : RelName.{u}) (V x : W.{u}) := Truth.all fun y =>
    ((Truth.atom (mem y Y)).and (Truth.atom (R x y))).imp (Truth.atom (mem y V))
  unfold Truth at t
  filter_upwards [IU1794.Extension.diagonal fun F => (own (front F)).and (own (back F)),
    IU1794.Extension.diagonal fun X => IU1794.Extension.diagonal fun Y =>
    IU1794.Extension.diagonal fun R => IU1794.Extension.diagonal fun V =>
    (own (Internal.cut X (along Y R V))).and (IU1794.Extension.diagonal (t Y R V))]
    with M f k G
  refine ⟨f,fun _ hx _ hy _ hr _ hv => ?_⟩
  obtain ⟨o,u⟩ := k _ hx _ hy _ hr _ hv
  exact ⟨o,fun _ h => u _ h G⟩

theorem trace_relation (l : Linked H m) (k : Relations G) (a : Local M A) (d : Local M D)
    (R : RelName.{u}) (hr : Own M R) (r : Points G a → Points G d → Prop)
    (c : ∀ (i : Points G a) (j : Points G d) x y, Same G i.raw x → Same G j.raw y →
      (G.holds (R x y) ↔ r i j)) {Z : SetObj.{u}} (hz : Z ∈ extension H) :
    InternalSet H G a {i | ∀ j, r i j → pt H j ∈ Z} := by
  obtain ⟨V,hv,e⟩ := (l.toChart.range l.code l.read l.faithful _).mp hz
  obtain ⟨o,t⟩ := k.2 _ a.car _ d.car _ hr _ hv
  refine trace_cut l _ o _ (fun i x hx s => ?_)
  rw [t _ hx]
  constructor
  · intro u j q
    have p := (c i j x _ s (reflexive _ _)).mpr q
    exact (PSet.Mem.congr_right e).mpr ((member l j.owned hv).mpr (u _ j.owned ⟨j.full,p⟩))
  · intro u y hy q
    let j := Points.make d y hy q.1
    have w : Same G j.raw y := Points.raw_make _ _ _ _
    have b := (member l j.owned hv).mp ((PSet.Mem.congr_right e).mp
      (u j ((c i j _ _ s w).mp q.2)))
    exact b.move w (reflexive _ _)

theorem Codes.at {f : Points G a →* Points G d} {F : W.{u}} (c : Codes f F)
    (i : Points G a) (j : Points G d) (x y) (e : Same G i.raw x) (w : Same G j.raw y) :
    In G (pair x y) F ↔ f i = j :=
  ⟨fun h => (c.2 i j).mp (Internal.edge_move h e.symm w.symm),
   fun h => Internal.edge_move ((c.2 i j).mpr h) e w⟩

end IU1796.OrdinaryGroups
