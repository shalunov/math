import IU1635Earlier
/-! Combine the two marked supports and bound the overlaps across
the two supports below the prescribed common strengthening. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section
universe u
namespace IU1635.Gates.Script
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows ShelahActual
open DeltaCount (Stage)
open MixedSupport.Gate
variable {Λ θ ν : Cardinal.{u}} {g : Gates θ ν}
local notation "V" => Stage (succ ν)
local notation "T" => Stage θ
local notation "P" => Prep θ ν
local notation "B" => PosetRO P
local notation "Atom" => ExactAtom V
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
variable (s : Script g) {A : Set (Stage θ)}

local notation "E" => Set (T × Atom)

structure Plan (s : Script g) where
  a : Bool → g.Full
  marked : ∀ b, s.Prepared (a b)
  agree : ∀ b c x y, x ∈ (a b).val.2.graph.vertices → y ∈ (a b).val.2.graph.vertices →
    x ∈ (a c).val.2.graph.vertices → y ∈ (a c).val.2.graph.vertices →
    ((a b).val.2.graph.edge x y ↔ (a c).val.2.graph.edge x y)
  moves : E
  small : #moves < ν
  side : ∀ u, u ∈ moves ↔ ∃ b, u ∈ (a b).val.2.entries
  inj : ∀ {i x y z w}, (i,.image x z) ∈ moves → (i,.image y w) ∈ moves → (x = y ↔ z = w)
  safe : ∀ {i x z}, (i,.image x z) ∈ moves → (i,.outside z) ∉ moves
  p : P
  lower : ∀ b, p ≤ (a b).val.1
  points : Set V
  short : #points < ν
  cover : ∀ b, (a b).val.2.graph.vertices ⊆ points
  separate : ∀ i ∈ Prod.fst '' moves, ∀ j ∈ Prod.fst '' moves, i ≠ j →
    ∀ z : V, z ∉ points → condition p ≤ (s.owner i z ⊓ s.owner j z)ᶜ

theorem plan (h : ν.IsRegular) (a b : g.Full) (ha : s.Prepared a) (hb : s.Prepared b)
    (hc : Clean a.val.2 b.val.2) (p : P) (hp : p ≤ a.val.1) (hp' : p ≤ b.val.1) :
    ∃ m : Plan s, m.p ≤ p ∧ m.a false = a ∧ m.a true = b := by
  let U := a.val.2.entries ∪ b.val.2.entries
  let I := Prod.fst '' U
  let e : I ↪ T := ⟨Subtype.val,Subtype.val_injective⟩
  have hu : #U < ν := (mk_union_le _ _).trans_lt
    (add_lt_of_lt h.aleph0_le a.val.2.small b.val.2.small)
  have hi : #I < ν := mk_image_le.trans_lt hu
  let W (i : I) := printedSuccessorRoster h.aleph0_le (s.M i.val)
  have hw (i : I) : sub (W i) (stationaryRowName (e i)) = ⊤ := by
    obtain ⟨J,ps,hst⟩ := s.station i.val
    exact printedSuccessorRoster_owned h.aleph0_le _ hst
  obtain ⟨r,hr,Y,hy,ho⟩ := printed_active_owner_marks h I hi e W hw p
  refine ⟨⟨(fun k => if k then b else a),?_,?_,U,hu,?_,fun {i _ _ _ _} => (hc.2 i).1 _ _ _ _,
      fun {i x z} => (hc.2 i).2 x z,r,?_,
      (a.val.2.graph.vertices ∪ b.val.2.graph.vertices) ∪ Y,?_,?_,?_⟩,hr,rfl,rfl⟩
  · rintro (_|_)
    · exact ha
    exact hb
  · rintro (_|_) (_|_) x y x₁ y₁ x₂ y₂
    · exact Iff.rfl
    · exact hc.1 x ⟨x₁,x₂⟩ y ⟨y₁,y₂⟩
    · exact (hc.1 x ⟨x₂,x₁⟩ y ⟨y₂,y₁⟩).symm
    exact Iff.rfl
  · intro u
    exact ⟨fun h => h.elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩),by
      rintro ⟨(_|_),e⟩
      · exact Or.inl e
      exact Or.inr e⟩
  · rintro (_|_)
    · exact hr.trans hp
    exact hr.trans hp'
  · exact (mk_union_le _ _).trans_lt (add_lt_of_lt h.aleph0_le
      ((mk_union_le _ _).trans_lt (add_lt_of_lt h.aleph0_le a.val.2.graph.small b.val.2.graph.small)) hy)
  · rintro (_|_) _ hz
    · exact Or.inl (Or.inl hz)
    exact Or.inl (Or.inr hz)
  · intro i hi j hj ne z hz
    exact (ho ⟨i,hi⟩ ⟨j,hj⟩ (fun h => ne (congrArg Subtype.val h)) z
      (fun e => hz (Or.inr e))).trans (compl_le_compl (inf_le_inf (s.owner_le h i z) (s.owner_le h j z)))

namespace Plan
variable {s : Script g} (m : Plan s)

abbrev stages := Prod.fst '' m.moves

def task (d : V) : E :=
  {u ∈ m.moves | u.2.targetVertex = d} ∪
    (fun i => (i,ExactAtom.outside d)) '' {i ∈ m.stages | ∀ x, (i,.image x d) ∉ m.moves}

theorem task_small (h : ν.IsRegular) (d : V) : #(m.task d) < ν :=
  (mk_union_le _ _).trans_lt (add_lt_of_lt h.aleph0_le
    ((mk_le_mk_of_subset (sep_subset _ _)).trans_lt m.small)
    (mk_image_le.trans_lt ((mk_le_mk_of_subset (sep_subset _ _)).trans_lt
      (mk_image_le.trans_lt m.small))))

theorem task_at {d : V} {u : T × Atom} (hu : u ∈ m.task d) :
    u.1 ∈ m.stages ∧ u.2.targetVertex = d := by
  rcases hu with h|⟨i,hi,rfl⟩
  · exact ⟨mem_image_of_mem _ h.1,h.2⟩
  exact ⟨hi.1,rfl⟩

theorem task_image {d : V} {i : T} {x z : V} (h : (i,.image x z) ∈ m.task d) :
    (i,.image x z) ∈ m.moves := by
  rcases h with h|⟨_,_,he⟩
  · exact h.1
  cases he

theorem task_safe {d : V} {i : T} {x : V} (h : (i,.image x d) ∈ m.moves) :
    (i,.outside d) ∉ m.task d := by
  rintro (hh|⟨j,hj,e⟩)
  · exact m.safe h hh.1
  obtain rfl := (Prod.mk.inj e).1
  exact hj.2 x h

def Done (r : Data θ ν) (d : V) :=
  d ∈ r.graph.vertices ∧ m.task d ⊆ r.entries ∧
    ∀ b, d ∈ (m.a b).val.2.graph.vertices →
    ∀ z ∈ (m.a b).val.2.graph.vertices, z < d →
      (r.graph.edge d z ↔ (m.a b).val.2.graph.edge d z)

def Past (r : Data θ ν) (d : V) := ∀ z ∈ m.points, z < d → m.Done r z

theorem Past.mono {m : Plan s} {r w : Data θ ν} {d : V} (hp : m.Past r d)
    (hw : w ≤ r) : m.Past w d := by
  intro z hz hl
  obtain ⟨hv,ht,he⟩ := hp z hz hl
  refine ⟨hw.1.1 hv,ht.trans hw.2,?_⟩
  intro b hb x hx hlt
  exact (hw.1.2 z hv x (hp x (m.cover b hx) (hlt.trans hl)).1).trans (he b hb x hx hlt)

theorem Past.extends {m : Plan s} {r : Data θ ν} {d : V} (hp : m.Past r d) (b : Bool) :
    r ≤ earlier (m.a b).val.2 d := by
  refine ⟨⟨fun z hz => (hp z (m.cover b hz.1) hz.2).1,?_⟩,?_⟩
  · intro z hz x hx
    have he : r.graph.edge z x ↔ (m.a b).val.2.graph.edge z x := by
      rcases lt_trichotomy z x with hl|e|hl
      · have hh := (hp x (m.cover b hx.1) hx.2).2.2 b hx.1 z hz.1 hl
        exact ⟨fun h => (m.a b).val.2.graph.symmetric (hh.mp (r.graph.symmetric h)),
          fun h => r.graph.symmetric (hh.mpr ((m.a b).val.2.graph.symmetric h))⟩
      · subst x
        exact iff_of_true (r.graph.reflexive (hp z (m.cover b hz.1) hz.2).1)
          ((m.a b).val.2.graph.reflexive hz.1)
      exact (hp z (m.cover b hz.1) hz.2).2.2 b hz.1 x hx.1 hl
    exact ⟨fun e => ⟨hz.2,hx.2,he.mp e⟩,fun e => he.mpr e.2.2⟩
  · intro u hu
    have h := (m.marked b).2.1 _ hu.1
    exact (hp _ (m.cover b h) hu.2).2.1 (Or.inl ⟨(m.side _).mpr ⟨b,hu.1⟩,rfl⟩)

end Plan
end IU1635.Gates.Script
