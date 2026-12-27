import FirstEdge1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Weight
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary IU1795.Ordinary.Normalize
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K J L W Y : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}

def TrimLaw (G : Generic M B) :=
  ∀ a : Name B, Own M a → Own M (trim a) ∧
    ∀ t : Name B, Own M t → (In G t (trim a) ↔ In G t a ∧
      ∃ x : Name B, Own M x ∧ ∃ y : Name B, Own M y ∧ Same G t (pair x y) ∧
        ¬∃ z, Own M z ∧ WellOrderingRel z y ∧ In G (pair x z) a)

theorem trimLaw : ∀ᶠ M in club, ∀ G : Generic M B, TrimLaw G := by
  have law := diagonal fun a : Name B => (own (trim a)).and
    (diagonal fun t => trim_truth a t)
  filter_upwards [law] with M op G a ha
  exact ⟨(op _ ha).1,fun _ ht => (op _ ha).2 _ ht G⟩

theorem firstGraph (c : Frame V m) (l : TrimLaw G) {r : S.{u}} (hr : r ∈ V) :
    ∃ s ∈ V, ∀ i ∈ V, ∀ j ∈ V, pairSet i j ∈ s ↔ pairSet i j ∈ r ∧ First m r i j := by
  obtain ⟨a,ha⟩ := c.name hr
  obtain ⟨o,q⟩ := l _ ha.choose
  have hs := Full.ref m o
  refine ⟨_,c.inside hs,fun i hi j hj => ?_⟩
  obtain ⟨x,hx⟩ := c.name hi
  obtain ⟨y,hy⟩ := c.name hj
  rw [← Full.edge m hx hy hs,q _ (pairRef hx hy).choose,Full.edge m hx hy ha]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨u,hu,v,hv,e,no⟩
    obtain ⟨p,t⟩ := groundPair_inj ((eqRef (pairRef hx hy)
      (pairRef (Full.ref m hu) (Full.ref m hv))).mp e)
    have hi' : Full.Ref m u i := ⟨hu,p⟩
    refine ⟨v,⟨hv,t⟩,?_⟩
    rintro ⟨z,lt,w,hw,edge⟩
    exact no ⟨_,hw.choose,lt,(Full.edge m hi' hw ha).mpr edge⟩
  rintro ⟨v,hv,no⟩
  refine ⟨x,hx.choose,v,hv.choose,(eqRef (pairRef hx hy) (pairRef hx hv)).mpr (.refl _),?_⟩
  rintro ⟨z,hz,lt,e⟩
  exact no ⟨z,lt,_,Full.ref m hz,(Full.edge m hx (Full.ref m hz) ha).mp e⟩

/-- Uniformize only actual total internal relations between given sets. -/
def InternalChoice (V : S.{u}) :=
  ∀ {I Z r : S.{u}}, I ∈ V → Z ∈ V → r ∈ V →
    (∀ t ∈ r, ∃ i ∈ I, ∃ j ∈ Z, t.Equiv (pairSet i j)) →
    (∀ i ∈ I, ∃ j ∈ Z, pairSet i j ∈ r) →
    ∃ f ∈ V, SetFunction I Z f ∧ f ⊆ r

theorem chooseInternal (c : Frame V m) (l : TrimLaw G) : InternalChoice V := by
  intro I Z r hI hZ hr bound total
  obtain ⟨s,hs,q⟩ := firstGraph c l hr
  have d : Relation c (fun i j => pairSet i j ∈ s) := fun x y => (con c hs).edge x y
  obtain ⟨f,hf,mem⟩ := d.collect hI hZ
  have atPair (i) (hi : i ∈ I) (j) (hj : j ∈ Z) :=
    (mem.2 i hi j hj).trans (q _ (c.down hI hi) _ (c.down hZ hj))
  refine ⟨f,hf,⟨mem.1,fun i hi => ⟨?_,?_⟩⟩,PSet.subset_iff.mpr ?_⟩
  · obtain ⟨j,hj,e⟩ := total _ hi
    obtain ⟨k,hk,b⟩ := first_exists c (c.down hZ hj) e
    obtain ⟨_,_,_,u,v⟩ := bound _ hk
    have h := (PSet.Mem.congr_left (groundPair_inj v).2).mpr u
    exact ⟨k,h,(atPair _ hi _ h).mpr ⟨hk,b⟩⟩
  · intro j hj k hk x y
    obtain ⟨e,u⟩ := (atPair _ hi _ hj).mp x
    obtain ⟨g,v⟩ := (atPair _ hi _ hk).mp y
    exact first_unique u v e g
  intro t ht
  obtain ⟨_,hi,_,hj,e⟩ := mem.1 _ ht
  exact (PSet.Mem.congr_left e).mpr
    ((atPair _ hi _ hj).mp ((PSet.Mem.congr_left e).mp ht)).1

end IU1795.Ordinary.Weight
end
