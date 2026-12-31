import Inverse.Receiver

/-!
A.4.7, opening image law in martin-inverse-roots.tex.
All events below are actual sets of the model. The image laws compare
their preimage probabilities, including both cases of the cone dichotomy.
-/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {F L : Real M → M.obj} {P : Real M}

/-- Equality of the two pushforwards on every internal degree event.
The cone measure has values zero and one. An arbitrary model set E is
tested only on degrees, so extraneous elements have no effect. -/
def imageLaw (F : Real M → M.obj) (P : Real M) :=
  ∀ E : M.obj,
    (OnCone (fun x => M.mem (F x) E) ∧ AE (fun r => M.mem (degree (join P r)) E)) ∨
    (OnCone (fun x => ¬M.mem (F x) E) ∧ AE (fun r => ¬M.mem (degree (join P r)) E))

/-- Form the image set internally, without choosing output representatives. -/
theorem image_of_cone (f : DegreeMap F) (b : Real M) :
    ∃ E : M.obj, ∀ z, M.mem z E ↔ ∃ y, TLe b y ∧ F y = z := by
  obtain ⟨U,v⟩ := replace (M.power M.omega) (f.1.graph (RV.view (V.root M)))
  let I (z : M.obj) := ∃ y, TLe b y ∧ F y = z
  have d : D (base M) I := by
    apply D.exR
    let y := RV.view (V.last (base M))
    exact (D.TLe (RV.const b) y).and ((f.1.graph y).eq (V.root M).up)
  obtain ⟨E,q⟩ := sep U d
  refine ⟨E,fun z => (q z).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨y,_,rfl⟩ := h
  exact (v _).mpr ⟨y.v,(M.power_spec _ _).mpr y.sub,by rw [view_eq]⟩

theorem imageLaw.full (h : imageLaw F P) (E : M.obj) :
    OnCone (fun x => M.mem (F x) E) ↔ AE (fun r => M.mem (degree (join P r)) E) := by
  rcases h E with ⟨a,b⟩|⟨⟨c,n⟩,s⟩
  · exact ⟨fun _ => b,fun _ => a⟩
  constructor
  · rintro ⟨b,p⟩
    exact (n (join b c) (join_r _ _) (p _ (join_l _ _))).elim
  intro e
  obtain ⟨_,y,t⟩ := (e.both s).exists_mem
  exact (t y).elim

theorem imageLaw.translated (h : imageLaw F P) (f : DegreeMap F) : translated F P := by
  intro b
  obtain ⟨E,c⟩ := image_of_cone f b
  have a := (h.full E).mp ⟨b,fun y l => (c _).mpr ⟨y,l,rfl⟩⟩
  exact a.mono (fun _ p => (c _).mp p)

theorem imageLaw_iff (ad : AD M) (f : DegreeMap F) :
    imageLaw F P ↔ translated F P := by
  refine ⟨fun h => h.translated f,fun h E => ?_⟩
  let A := fun (_ : Real M) y => M.mem (F y) E
  have d : BiRegion M A := fun _ y => (f.1.graph y).mem (V.const E)
  have k : degreeClosed A := by
    intro _ x y e a
    unfold A at *
    rwa [← f.2.2 _ _ e]
  by_cases a : OnCone (A P)
  · left
    refine ⟨a,?_⟩
    obtain ⟨b,u⟩ := a
    apply (h b).mono
    rintro _ ⟨y,l,q⟩
    rw [←q]
    exact u y l
  right
  obtain ⟨b,u⟩ := negativeCone ad d k P a
  refine ⟨⟨b,u⟩,?_⟩
  apply (h b).mono
  rintro _ ⟨y,l,q⟩
  rw [←q]
  exact u y l

/-- Both inputs are ordinary model degree maps. The composition is
specified only through its action on degrees, without an index map.
AD already suffices, hence the statement applies under AD and DC. -/
theorem ordinary_degree_rectangles (ad : AD M) (f : DegreeMap F) (g : DegreeMap L)
    (v : doubleBound L) (h : imageLaw F P) :
    ∃ J : Real M → M.obj, DegreeMap J ∧ (∀ x y, L x = degree y → J x = F y) ∧
      imageLaw J P ∧ OnCone (readsUpper J) ∧
      ∀ Q, rectangles J P Q ∧ OnCone (fun T => ∃ S Z, lowerPlan J Q T S Z) := by
  obtain ⟨H,m,rfl⟩ := (degree_graph_iff F).mp f
  have u := h.translated f
  have j := composed_degree m g
  refine ⟨composed M H L,j,?_,(imageLaw_iff ad j).mpr (translated_comp ad g v u),
    actual_minimum ad m v u,fun Q =>
      ⟨inverse_rectangles ad m g v u Q,lower_plan ad m v u Q⟩⟩
  intro x y e
  exact congrArg (IU823FO.read M H) e

end Inverse
