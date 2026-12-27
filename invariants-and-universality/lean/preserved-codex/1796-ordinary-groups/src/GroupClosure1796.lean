import ReflectionMaps1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

structure Ready (G : Generic M C.{u}) : Prop where
  index : Access G Label.{u}
  empty : Own M (∅ : PSet.{u})
  forms : Available G
  code : ∀ D, Own M D → Names M D
  top : ∀ D, Own M D → ReadsOpen G D
  move : Shifts M
  int : Interiors G
  rel : Relations G
  support : Supported M
  interp : ∀ D, Own M D → Based D → Interpreted G D

theorem ready : ∀ᶠ M in club, ∀ G : Generic M C.{u}, Ready G := by
  filter_upwards [access (B := C.{u}) Label.{u},own (∅ : PSet.{u}),available.{u},
    names.{u},reads_open.{u},shifts.{u},interiors.{u},relations.{u},supported.{u},
    IU1796.Groups.interpreted.{u}] with M a e v n t q i k w b G
  exact ⟨a G,e,v G,n,t G,q,i G,k G,w,b G⟩

theorem maps_iff (l : Linked H m) (k : Ready G)
    (ha : Own M A) (ba : Based A) (hd : Own M D) (bd : Based D) :
    ByMap G D A ↔ ReceivesOrdinary H A D := by
  have ra := k.top _ ha
  have rd := k.top _ hd
  have n := k.code _ ha
  have p := k.code _ hd
  constructor
  · rintro ⟨a,s,d,t,h⟩
    obtain ⟨_,F,o,_,_,z⟩ := transfer_named l s t ra rd k.rel k.support n p ha hd k.int h
    exact ⟨read H F,inside l o,z⟩
  · intro h
    obtain ⟨a,s,_⟩ := k.interp _ ha ba
    obtain ⟨d,t,_⟩ := k.interp _ hd bd
    exact ⟨a,s,d,t,recover_named l s t ra rd (refines l k.move ha s k.int ra)
      (refines l k.move hd t k.int rd) n p h⟩

def Indexed (H : FilterOn M Cube.Condition.{u}) (D : WTests.{u}) :=
  ∃ F : W.{u}, Own M F ∧ MapsIn H (keys C Label.{u}) D.carrier F ∧
    ∀ x ∈ car H D, ∃ i ∈ axisSet M Label.{u}, pairSet i x ∈ read H F

theorem indexed (l : Linked H m) (ac : Access G Label.{u}) (h : Enumerated G d) :
    Indexed H D := by
  obtain ⟨f,b,L,o,_,w⟩ := h
  let t := fun i : Label.{u} => Raw.read L i
  have u : Own M t := ac.array L o
  have g := ac.code _ u
  have e : Edges (read H (graph t)) (slot (M := M)) (fun i => pt H (f i)) := by
    have c (i : ids M) := pairSet_congr (.refl (slot i))
      ((equal l (g.2.1 _ i.property) (f i).owned).mpr (w i))
    intro z
    rw [read,l.graph_mem ac u z]
    exact ⟨fun ⟨i,hi,s⟩ => ⟨⟨i,hi⟩,s.trans (c ⟨i,hi⟩)⟩,
      fun ⟨i,s⟩ => ⟨i.val,i.property,s.trans (c i).symm⟩⟩
  refine ⟨_,g.1,maps_in l ac.named d.car g.1 ?_,fun x hx => ?_⟩
  · have same : read H (keys C Label.{u}) = axisSet M Label.{u} := eval_check _ _ _
    rw [same]
    exact e.function (slot_range M) (slot_unique l ac) (fun i => (reps l d).mem (f i))
  · obtain ⟨y,v⟩ := (reps l d x).mp hx
    obtain ⟨i,rfl⟩ := b y
    exact ⟨_,(slot_range M).mem i,(e.read (slot_unique l ac) i x).mpr v⟩

end IU1796.OrdinaryGroups
