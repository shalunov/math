import GuestMaps1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Images
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {P A E F D₀ Z δ ν h i k t x y z w b a f β table : S.{u}}
  {g d : Raw.{u}} {H : Hosts V} {N : Clock O}

/-- Replace only the codomain of A by its internal range. -/
theorem ontoRange (c : Frame V m) (hp : P ∈ V) (hx : x ∈ V) (ha : A ∈ V)
    (q : SetFunction P x A) :
    ∃ R ∈ V, Normalize.sub R x ∧ Enumerates V P R A := by
  obtain ⟨R,hr,p⟩ := separate c hx (fun t => ∃ i ∈ P, pairSet i t ∈ A)
    ((con c hp).some ((con c ha).edge (var c) (var c).wk))
  have sub : Normalize.sub R x := fun _ h => ((p _).mp h).1
  refine ⟨R,hr,sub,ha,⟨?_,?_⟩,fun _ h => ((p _).mp h).2⟩
  · intro z hz
    obtain ⟨i,hi,t,ht,e⟩ := q.1 _ hz
    exact ⟨i,hi,t,(p t).mpr ⟨ht,i,hi,(PSet.Mem.congr_left e).mp hz⟩,e⟩
  intro i hi
  obtain ⟨t,ht,u⟩ := (q.2 i hi).1
  exact ⟨⟨t,(p t).mpr ⟨ht,i,hi,u⟩,u⟩,fun _ _ _ _ => unique q⟩

/-- Restrict the given embedding to the range, then apply Weight.compose. -/
theorem imageGraph (c : Frame V m) (hp : P ∈ V) (hx : x ∈ V) (hy : y ∈ V)
    (ha : A ∈ V) (q : SetFunction P x A) (he : E ∈ V) (e : SetFunction x y E) :
    ∃ F ∈ V, Graph P y F (alongList x A E) := by
  obtain ⟨R,hr,s,u⟩ := ontoRange c hp hx ha q
  have d : Relation c (fun t v => pairSet t v ∈ E) := fun a b => (con c he).edge a b
  have total : MapsTo R y (fun t v => pairSet t v ∈ E) := fun _ h => e.2 _ (s _ h)
  obtain ⟨L,hl,l⟩ := d.graph hr hy total
  obtain ⟨F,hf,p⟩ := Weight.compose c hp hr hy u hl l.1
  refine ⟨F,hf,p.1,fun i hi v hv => (p.2 i hi v hv).trans ?_⟩
  constructor
  · rintro ⟨_,ht,a,b⟩
    exact ⟨_,s _ ht,a,(l.2 _ ht _ hv).mp b⟩
  rintro ⟨_,_,a,b⟩
  have ht := (typed u.2.1 a).2
  exact ⟨_,ht,a,(l.2 _ ht _ hv).mpr b⟩

/-- A supplied internal vector assignment on exactly the face/time product. -/
structure Vectors (V Z O : S.{u}) (g : Raw.{u}) (P A : S.{u}) : Prop where
  domain : P ∈ V
  product : rectangle Z O P
  inside : A ∈ V
  vectors : SetFunction P g.X A

structure PointImages (H : Hosts V) (h Z O : S.{u}) (g d : Raw.{u}) (P A E F : S.{u}) : Prop where
  internal : F ∈ V
  graph : Graph P d.X F (alongList g.X A E)
  data : H.pointData O h Z F

theorem pointImages (c : Frame V m) (s : AdditiveGuest V g) (q : Hom V g d E)
    (l : (d.indexed K β).Laws V K) (r : Reads H h (d.indexed K β)) (v : Vectors V Z O g P A) :
    ∃ F, PointImages H h Z O g d P A E F := by
  obtain ⟨F,hf,p⟩ := imageGraph c v.domain s.sound.carrier l.carrier
    v.inside v.vectors q.inside q.inj.1
  refine ⟨F,hf,p,hf,fun z hz k hk => ?_⟩
  obtain ⟨u,hu,e⟩ := (p.1.2 _ ((prodPair v.product).mpr ⟨hz,hk⟩)).1
  exact ⟨u,r.pool _ hu,(r.pt _).mpr hu,e⟩

namespace PointImages
variable (p : PointImages H h Z O g d P A E F)
include p

theorem uniqueValue (u : pairSet i x ∈ F) (v : pairSet i y ∈ F) : x.Equiv y :=
  unique p.graph.1 u v

theorem given (v : Vectors V Z O g P A) (q : Hom V g d E) (a : pairSet i x ∈ A) :
    pairSet i y ∈ F ↔ pairSet x y ∈ E := by
  constructor
  · intro e
    obtain ⟨hi,hy⟩ := typed p.graph.1 e
    obtain ⟨_,_,w,u⟩ := (p.graph.2 _ hi _ hy).mp e
    exact (PSet.Mem.congr_left (pairSet_congr (unique v.vectors a w) (.refl _))).mpr u
  intro e
  obtain ⟨hi,hx⟩ := typed v.vectors a
  exact (p.graph.2 _ hi _ (typed q.inj.1 e).2).mpr ⟨_,hx,a,e⟩

theorem inverseGiven (v : Vectors V Z O g P A) (q : Hom V g d E) (e : pairSet x y ∈ E) :
    pairSet i y ∈ F ↔ pairSet i x ∈ A := by
  refine ⟨fun u => ?_,fun a => (p.given v q a).mpr e⟩
  obtain ⟨hi,hy⟩ := typed p.graph.1 u
  obtain ⟨_,ht,w,a⟩ := (p.graph.2 _ hi _ hy).mp u
  have eq := q.inj.2 _ hy _ ht _ (typed q.inj.1 e).1 a e
  exact (PSet.Mem.congr_left (pairSet_congr (.refl _) eq)).mp w

end PointImages

end IU1795.Ordinary.Images
end
