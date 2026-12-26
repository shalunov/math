import IU1635Plant
/-! At a target d first decide the expanded list on the original
proper prefixes, restrict it to the earlier targets, and plant d.
At a limit use the literal union of both graph and atom supports. -/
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

def Through (m : Plan s) (d : V) (q : g.OrderAt A) : Prop :=
  q.val.1 ≤ m.p ∧ Inside q.val.2 ∧ (∀ z ∈ q.val.2.graph.vertices, z ≤ d) ∧
    m.Past q.val.2 d ∧ m.Done q.val.2 d

theorem advance (h : ν.IsRegular) (sat : s.Saturate A) (hs : m.stages ⊆ A)
    (r : g.OrderAt A) (hr : r.val.1 ≤ m.p) (hb : Below r.val.2 d) (hp : m.Past r.val.2 d) :
    ∃ q ≤ r, m.Through d q := by
  obtain ⟨v,hv,hS⟩ := sat r (m.task d) (m.task_small h d) (fun _ e => hs (m.task_at e).1)
  obtain ⟨u,hu,_,he,ht⟩ := targets_dense h v
  have hu' := hu.trans hv
  have hR : ∀ {i x y z w}, (i,.image x z) ∈ u.val.2.entries ∪ m.task d →
      (i,.image y w) ∈ u.val.2.entries ∪ m.task d → Ready s.real i x y u.val.1 u.val.2 := by
    intro i x y z w e f
    rw [he] at e f
    exact ready_mono s.real (hS e f) hu.1 hu.2
  have hd : SourceComplete s.real u.val.1 u.val.2 :=
    fun {_ _ _ _ _} e f => hR (Or.inl e) (Or.inl f)
  let q := insert _ _ (s.legal_earlier (p := u) hd ht d)
  have hq := earlier_extends hb hu'.2
  have hlow : q.val.1 ≤ m.p := hu'.1.trans hr
  have hdec : ∀ {i x y z}, (i,.image x d) ∈ m.moves → (i,.image y z) ∈ q.val.2.entries →
      condition (prior i q) ≤ s.bit i x y ∨ condition (prior i q) ≤ (s.bit i x y)ᶜ := by
    intro i x y z hx hy
    have ha := new_allowed hx hlow
    exact s.keep_earlier (hR (Or.inr (Or.inl ⟨hx,rfl⟩)) (Or.inl hy.1))
      (ha.2.trans (s.allowed_owner (x := x))) le_rfl ha.1
      ((s.allowed (p := q) hy).1.trans hy.2) (q := prior i q) rfl
  let f : Place m d := ⟨q,hlow,earlier_below ht d,hp.mono hq,hdec⟩
  have hside : ∀ a ∈ (f.nextData h).entries, a.1 ∈ A := by
    rintro a (ha|ha)
    · exact u.property.1 _ ha.1
    exact hs (m.task_at ha).1
  have hl := (f.stronger h).trans hq
  exact ⟨⟨(q.val.1,f.nextData h),hside,f.next_legal h⟩,⟨hu'.1,hl⟩,
    hlow,(f.bounded h).1,(f.bounded h).2,hp.mono hl,f.done h⟩

theorem Done.mono {r w : Data θ ν} (hd : m.Done r d) (hp : m.Past r d) (hw : w ≤ r) :
    m.Done w d := by
  refine ⟨hw.1.1 hd.1,hd.2.1.trans hw.2,?_⟩
  intro b hb x hx hl
  exact (hw.1.2 _ hd.1 _ (hp x (m.cover b hx) hl).1).trans (hd.2.2 b hb x hx hl)

theorem collect (h : ν.IsRegular) {I : Type u} [LinearOrder I] [WellFoundedLT I]
    (hi : #I < ν) (z : I → V) (a : I → g.OrderAt A) (ha : Antitone a)
    (hc : ∀ i, m.Through (z i) (a i)) :
    ∃ r : g.OrderAt A, r.val.1 ≤ m.p ∧ (∀ i, r ≤ a i) ∧ Inside r.val.2 ∧
      (∀ x ∈ r.val.2.graph.vertices, ∃ i, x ≤ z i) ∧ (∀ i, m.Done r.val.2 (z i)) := by
  obtain ⟨p,hp,hle⟩ := lowerBound_below_wellOrder (coherent_rows_closed_short h) hi
    (fun i => (a i).val.1) (fun _ _ e => (ha e).1) (fun i => (hc i).1)
  let F := graphUnion h hi (fun i => (a i).val.2.graph)
  let w : Data θ ν := ⟨F,⋃ i, (a i).val.2.entries,
    (card_iUnion_lt_iff_forall_of_isRegular h hi).mpr fun i => (a i).val.2.small⟩
  have hw (i : I) : w ≤ (a i).val.2 :=
    ⟨graphUnion_stronger h hi _ (fun j k =>
      ⟨max j k,(ha (le_max_left _ _)).2.1,(ha (le_max_right _ _)).2.1⟩) i,
      fun _ e => mem_iUnion.mpr ⟨i,e⟩⟩
  have hs : ∀ u ∈ w.entries, u.1 ∈ A := by
    intro u hu
    obtain ⟨i,e⟩ := mem_iUnion.mp hu
    exact (a i).property.1 u e
  have hl : g.Legal p w := by
    intro t x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have le (k : I) : (p,cut t w) ≤ ((a k).val.1,cut t (a k).val.2) :=
      ⟨hle k,Gates.cut_mono _ (hw k)⟩
    refine ⟨(g.one t x).lower (le i) ((a i).property.2 t x hi).1,?_⟩
    intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact (g.two t x y).lower (le (max i j)) (((a (max i j)).property.2 t x
      ((ha (le_max_left _ _)).2.2 hi)).2 y ((ha (le_max_right _ _)).2.2 hj))
  refine ⟨⟨(p,w),hs,hl⟩,hp,fun i => ⟨hle i,hw i⟩,?_,?_,
    fun i => (hc i).2.2.2.2.mono (hc i).2.2.2.1 (hw i)⟩
  · intro u hu
    obtain ⟨i,he⟩ := mem_iUnion.mp hu
    exact (hw i).1.1 ((hc i).2.1 _ he)
  intro x hx
  obtain ⟨i,he⟩ := mem_iUnion.mp hx
  exact ⟨i,(hc i).2.2.1 x he⟩

end Plan
end IU1635.Gates.Script
