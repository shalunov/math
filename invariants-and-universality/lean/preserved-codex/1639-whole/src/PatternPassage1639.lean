import PatternSystems1639

/-! Transport of a concrete guest on every branch to the group of
sections of one host. Both tests use actual quotient homomorphisms. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle
variable {B : Type} [CompleteBooleanAlgebra B] {p q r : B} {κ μ : Cardinal.{0}}
variable {C : Type} [CommGroup C] {G H : Type} [Group G] [Group H]
    {m n : ℕ}

variable {L : Ladder} {s : Rung → B} {V : ℕ → B} {S : System n}
  {I : Type} {F : I → Fiber K B} {E : EqValue B H}

structure Examples (S : System n) (p : B) (V : ℕ → B) (f : Tag → Tag → Bool) where
  G : Type
  inst : Group G
  D : EqValue B G
  models : SectionModels p V D
  tuple : Tag → Fin n → G
  Y : B → Type
  group : ∀ r, Group (Y r)
  eval : ∀ r, G →* Y r
  exactEq : ∀ r, ⊥ < r → r ≤ p → ∀ x y, eval r x = eval r y ↔ r ≤ D.eq x y
  realizes : ∀ r, ⊥ < r → r ≤ p →
    IntervalRealizes (S.phi (Y r)) (S.psi (Y r)) f (fun j => eval r ∘ tuple j)

attribute [instance] Examples.inst Examples.group

def Guest (S : System n) (p : B) (V : ℕ → B) :=
  ∀ f : Tag → Tag → Bool, Nonempty (Examples S p V f)

theorem pattern_intro {T : Test B (Fin n → H)} (hT : T.phi = evt S E)
    (a : Tag → Fin n → H)
    (h1 : ∀ i ξ x, x ∈ zone L i ξ → ∀ b r, r ≤ p → ⊥ < r → r ≤ sign b (s ξ) →
      S.phi _ b ((con r E).mk' ∘ a x) ((con r E).mk' ∘ a (topTag L i)))
    (h2 : ∀ i ξ x z, x ∈ zone L i ξ → z ∈ zone L i ξ → x < z →
      ∀ r, r ≤ p → ⊥ < r → r ≤ (s ξ)ᶜ → S.psi _ ((con r E).mk' ∘ a x)
      ((con r E).mk' ∘ a z) ((con r E).mk' ∘ a (topTag L i))) :
    Pattern T L s p a := by
  constructor
  · intro i ξ x hx b q hq hb
    rw [hT]
    exact evt_intro fun _ h hp => h1 i ξ x hx b _ (h.trans hq) hp (h.trans hb)
  intro i ξ x z hx hz hlt w q hq hp he f₀ f₁ f₂
  rw [hT] at f₀ f₁ f₂
  obtain ⟨r,hr,hrq,ha⟩ := evt_part hq f₀
  obtain ⟨u,hu,hur,hb⟩ := evt_part hr (hrq.trans f₁)
  obtain ⟨d,hd,hdu,hc⟩ := evt_part hu (hur.trans (hrq.trans f₂))
  have hδ := hdu.trans (hur.trans hrq)
  exact S.exclude _ _ _ _ _ (ha d (hdu.trans hur) hd) (hb d hdu hd) (hc d le_rfl hd)
    (h2 i ξ x z hx hz hlt d (hδ.trans hp) hd (hδ.trans he))

theorem host_pattern (g : Guest S p V) (a : Accept p V I F)
    (T : ∀ i, Test B (Fin n → (F i).Point))
    (ht : ∀ i, (T i).phi = evt S (F i).congruence) (L : Ladder) (s : Rung → B) :
    ∃ i, ∃ q : B, ⊥ < q ∧ ∃ t, Pattern (T i) L s q t := by
  classical
  choose f hf using branch_table L
  let W (t : Branch) := (g (f t)).some
  let M := ∀ t : Branch, (W t).G
  let D t := (W t).D
  let u (j : Tag) (w : Fin n) : M := fun t => (W t).tuple j w
  let A := Subgroup.closure (tupleEntries u)
  let z (j : Tag) (w : Fin n) : A := ⟨u j w,Subgroup.subset_closure ⟨(j,w),rfl⟩⟩
  have hk := second_regular.{0}.aleph0_le
  have hA : #A ≤ K := subgroup_closure_card_le hk (tupleEntries_card hk u)
  obtain ⟨i,q,hq,hqp,m,hm⟩ := a A hA _
    (blend_laws s (D := D) (fun t => (W t).models) A)
  let E := (F i).congruence
  let Y (r : B) (b : Cloud s r) := (W b.val.2).Y b.val.1
  let ev (r : B) (b : Cloud s r) : A →* Y r b :=
    ((W b.val.2).eval b.val.1).comp ((Pi.evalMonoidHom (fun t => (W t).G) b.val.2).comp A.subtype)
  have pass (r : B) (hr : r ≤ q) (hr' : ⊥ < r) :
      Passage ((con r E).mk'.comp m) (ev r) := by
    have h (x y : A) (b : Cloud s r) : ev r b x = ev r b y ↔
        b.val.1 ≤ (D b.val.2).eq (x.val b.val.2) (y.val b.val.2) :=
      (W _).exactEq _ b.property.1 (b.property.2.1.trans (hr.trans hqp)) _ _
    constructor
    · intro x y he
      apply (project_eq r E (m x) (m y)).mpr
      exact (hm x y r hr).mpr (cloud_yes fun b => (h x y b).mp (he b))
    intro x y he hxy
    have he' := (hm x y r hr).mp ((project_eq r E (m x) (m y)).mp hxy)
    exact cloud_no hr' (fun b e => he b ((h x y b).mpr e)) he'
  have hreal (r : B) (hr : r ≤ q) (b : Cloud s r) :
      IntervalRealizes (S.phi (Y r b)) (S.psi (Y r b)) (f b.val.2)
        (fun j => ev r b ∘ z j) :=
    (W _).realizes _ b.property.1 (b.property.2.1.trans (hr.trans hqp))
  have above (j ξ) : roof L j ξ < topTag L j :=
    intervalDistinctTags_above second_regular first_lt_second L.ladder j _
  refine ⟨i,q,hq,fun j => m ∘ z j,pattern_intro (ht i) _ ?_ ?_⟩
  · intro j ξ x hx b r hr hr' hv
    apply S.pair (pass r hr hr') b (z x) (z (topTag L j))
    intro k
    have hh := (hreal r hr k).1 (hx.2.trans (above j ξ))
    rw [hf _ j ξ x hx,k.property.2.2.read (k.property.2.1.trans hv)] at hh
    exact hh
  intro j ξ x y hx hy hxy r hr hr' hv
  apply S.triple (pass r hr hr') (z x) (z y) (z (topTag L j))
  intro k
  apply (hreal r hr k).2 hxy (hy.2.trans (above j ξ))
  intro w hw
  rw [hf _ j ξ w ⟨hx.1.trans_le hw.1,hw.2.trans_lt hy.2⟩]
  exact k.property.2.2.read (b := false) (k.property.2.1.trans hv)

theorem boundary_count (g : Guest S p V) (a : Accept p V I F)
    (r : Reflects B L) (ht : Thin K B) (hs : Separated B Rung Theta) : Theta ≤ #I := by
  choose T hT using fun i => host_test S (F i).congruence (net_points (F i))
  exact pattern_count T r ht hs (host_pattern g a T hT L)

end IU1639.NamedGroup.Successive
