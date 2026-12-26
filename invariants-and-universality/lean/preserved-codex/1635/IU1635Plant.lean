import IU1635Signs
/-! Add one new vertex with exactly its required signs. The resulting
condition carries all original atoms at the vertex and all auxiliary
range exclusions on the combined support. -/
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

namespace Plan
variable {s : Script g} {m : Plan s} {d z : Stage (succ ν)} {i j : Stage θ} {x y : Stage (succ ν)}

namespace Place
variable (f : Place m d)

def shade (z : V) :=
  (∃ b, (m.a b).val.2.graph.edge d z) ∨
  ∃ i x y, (i,.image x d) ∈ m.moves ∧ (i,.image y z) ∈ f.q.val.2.entries ∧
    condition (prior i f.q) ≤ s.bit i x y

theorem fixed (b : Bool) (hb : d ∈ (m.a b).val.2.graph.vertices)
    (hz : z ∈ (m.a b).val.2.graph.vertices) : f.shade z ↔ (m.a b).val.2.graph.edge d z := by
  refine ⟨?_,fun e => Or.inl ⟨b,e⟩⟩
  rintro (⟨c,hc⟩|⟨i,x,y,hx,hy,h⟩)
  · obtain ⟨hd,hz'⟩ := (m.a c).val.2.graph.supported hc
    exact (m.agree c b d z hd hz' hb hz).mp hc
  by_contra hn
  exact incompatible_decided_signs _ _ h ((f.agrees hx hy b hb hz).2 hn)

theorem prescribed (hx : (i,.image x d) ∈ m.moves) (hy : (i,.image y z) ∈ f.q.val.2.entries) :
    Sign (prior i f.q) (s.bit i x y) (f.shade z) := by
  constructor
  · rintro (⟨b,e⟩|⟨j,v,w,hv,hw,hh⟩)
    · exact (f.agrees hx hy b ((m.a b).val.2.graph.supported e).1
        ((m.a b).val.2.graph.supported e).2).1 e
    by_cases hij : i = j
    · subst j
      have e₁ := (m.inj hx hv).mpr rfl
      have e₂ := (s.images (p := f.q) hy hw).1.mpr rfl
      subst v w
      exact hh
    obtain ⟨b,hb,hz⟩ := f.overlap hx hy hv hw hij
    exact (f.agrees hx hy b hb hz).1 ((f.fixed b hb hz).mp (Or.inr ⟨j,v,w,hv,hw,hh⟩))
  intro hn
  exact (f.decides hx hy).resolve_left (fun h => hn (Or.inr ⟨i,x,y,hx,hy,h⟩))

def nextData (h : ν.IsRegular) : Data θ ν :=
  ⟨graphPlant h f.q.val.2.graph d f.shade,f.q.val.2.entries ∪ m.task d,
    (mk_union_le _ _).trans_lt (add_lt_of_lt h.aleph0_le f.q.val.2.small (m.task_small h d))⟩

theorem fresh : d ∉ f.q.val.2.graph.vertices := fun e => (f.below.2 d e).false

theorem stronger (h : ν.IsRegular) : f.nextData h ≤ f.q.val.2 :=
  ⟨graphPlant_stronger h _ f.fresh _,subset_union_left⟩

theorem done (h : ν.IsRegular) : m.Done (f.nextData h) d := by
  refine ⟨mem_insert _ _,subset_union_right,?_⟩
  intro b hb z hz hl
  exact (graphPlant_sign h _ f.fresh (f.past z (m.cover b hz) hl).1 f.shade).trans (f.fixed b hb hz)

theorem bounded (h : ν.IsRegular) : Inside (f.nextData h) ∧
    ∀ z ∈ (f.nextData h).graph.vertices, z ≤ d := by
  constructor
  · rintro u (hu|hu)
    · exact (f.stronger h).1.1 (f.below.1 u hu)
    exact mem_insert_iff.mpr (Or.inl (m.task_at hu).2)
  intro z hz
  rcases mem_insert_iff.mp hz with rfl|e
  · exact le_rfl
  exact (f.below.2 z e).le

theorem no_ban (h : ν.IsRegular) (hx : (i,.image x z) ∈ (f.nextData h).entries) :
    (i,.outside z) ∉ (f.nextData h).entries := by
  rintro (hn|hn) <;> rcases hx with he|he
  · exact (image_outside s.real (prior i f.q) x z z).mp ((f.q.property.2 i _ he).2 _ hn) rfl
  · exact (show z < d from f.below.2 _ (f.below.1 _ hn)).ne (m.task_at he).2
  · exact (show z < d from f.below.2 _ (f.below.1 _ he)).ne (m.task_at hn).2
  · have e : z = d := (m.task_at he).2
    subst z
    exact m.task_safe (m.task_image he) hn

theorem mixed (h : ν.IsRegular) (r : g.Before i)
    (hr : r.val = (f.q.val.1,cut i (f.nextData h)))
    (hx : (i,.image x d) ∈ m.moves) (hy : (i,.image y z) ∈ f.q.val.2.entries) :
    r.val ∈ g.two i (.image x d) (.image y z) ∧ r.val ∈ g.two i (.image y z) (.image x d) := by
  have hv : d ∈ r.val.2.graph.vertices := by rw [hr]; exact (f.done h).1
  have hz : z ∈ f.q.val.2.graph.vertices := f.below.1 _ hy
  have hle : r ≤ prior i f.q := by
    change r.val ≤ _
    rw [hr]
    exact ⟨le_rfl,Gates.cut_mono _ (f.stronger h)⟩
  have hw : z ∈ r.val.2.graph.vertices := hle.2.1.1 hz
  have he : r.val.2.graph.edge d z ↔ f.shade z := by
    rw [hr]
    exact graphPlant_sign h _ f.fresh hz f.shade
  have hs : Sign r (s.real.bit i x y) (r.val.2.graph.edge d z) := by
    rw [he]
    exact ⟨fun e => (condition_mono hle).trans ((f.prescribed hx hy).1 e),
      fun e => (condition_mono hle).trans ((f.prescribed hx hy).2 e)⟩
  have ht := iff_of_false (f.distinct hx hy) (f.below.2 _ hz).ne.symm
  refine ⟨(image_test_iff s.real r x y d z hv hw).mpr ⟨ht,hs⟩,
    (image_test_iff s.real r y x z d hw hv).mpr ⟨?_,?_⟩⟩
  · exact iff_of_false (f.distinct hx hy).symm (f.below.2 _ hz).ne
  have e : s.real.bit i y x = s.real.bit i x y := s.sym i y x
  rw [e]
  exact ⟨fun h => hs.1 (r.val.2.graph.symmetric h),
    fun h => hs.2 (fun u => h (r.val.2.graph.symmetric u))⟩

theorem next_legal (h : ν.IsRegular) : g.Legal f.q.val.1 (f.nextData h) := by
  apply legal_by_prefix
  intro t r hr
  have le : r.val ≤ (prior t f.q).val := by
    rw [hr]
    exact ⟨le_rfl,Gates.cut_mono _ (f.stronger h)⟩
  intro a ha
  rw [← hr]
  constructor
  · rcases ha with ha|ha
    · exact (g.one _ _).lower le (f.q.property.2 _ _ ha).1
    cases a with
    | outside z => exact outside_one s.real r z
    | image x z =>
      apply (one_test_iff s.real r x z).mpr
      rw [hr]
      exact new_allowed (m.task_image ha) f.lower
  intro b hb
  cases a with
  | outside z =>
    cases b with
    | outside w => exact outside_outside s.real r z w
    | image y w => exact (outside_image s.real r z y w).mpr (fun e => f.no_ban h hb (e ▸ ha))
  | image x z =>
    cases b with
    | outside w => exact (image_outside s.real r x z w).mpr (fun e => f.no_ban h ha (e.symm ▸ hb))
    | image y w =>
      rcases ha with ha|ha <;> rcases hb with hb|hb
      · exact (g.two _ _ _).lower le ((f.q.property.2 _ _ ha).2 _ hb)
      · have ew : w = d := (m.task_at hb).2
        subst w
        exact (f.mixed h r hr (m.task_image hb) ha).2
      · have ez : z = d := (m.task_at ha).2
        subst z
        exact (f.mixed h r hr (m.task_image ha) hb).1
      have ez : z = d := (m.task_at ha).2
      have ew : w = d := (m.task_at hb).2
      subst z w
      have eq := (m.inj (m.task_image ha) (m.task_image hb)).mpr rfl
      subst y
      have hv : d ∈ r.val.2.graph.vertices := by rw [hr]; exact (f.done h).1
      exact (image_test_iff s.real r x x d d hv hv).mpr
        ⟨iff_of_true rfl rfl,fun _ => le_top.trans_eq (s.refl t x).symm,
          fun hn => (hn (r.val.2.graph.reflexive hv)).elim⟩

end Place
end Plan
end IU1635.Gates.Script
