import MixedSupportGateLimits

/-! Literal successor decomposition on the owner's actual condition types. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace MixedSupport.Gate
open Set Order Cardinal Ordinal EastonGround EastonBV EastonBV.Name LockedRows ShelahActual IU1635
open DeltaCount (Stage)
variable {θ ν : Cardinal.{u}} {g : Gates θ ν}
local notation "T" => Stage θ
local notation "V" => Stage (succ ν)
local notation "P" => Prep θ ν
local notation "Atom" => ExactAtom V
variable {i : Stage θ} {H : Name (PosetRO (Prep θ ν))}
  {M : Stage (succ ν) → ActualStation H} {R : Name (PosetRO (g.Before i))}

/-- Exactly the final field of the owner's Signed predicate at i. -/
def Tests (g : Gates θ ν) (i : T) {H : Name (PosetRO P)} (M : V → ActualStation H)
    (R : Name (PosetRO (g.Before i))) : Prop :=
  ∀ p : g.Before i,
    (∀ a : Atom, p.val ∈ g.one i a ↔ condition p ≤ stageOneTest (g.head (Iio i)) M a) ∧
    ∀ a b : Atom, p.val ∈ g.two i a b ↔ condition p ≤ stageTwoTest (g.head (Iio i)) R a b

def slice (i : T) (d : Data θ ν) : Set Atom := {a | (i,a) ∈ d.entries}

theorem slice_small (i : T) (d : Data θ ν) : #(slice i d) < ν := by
  let j (x : slice i d) : d.entries := ⟨(i,x.val),x.property⟩
  have hj : Function.Injective j := fun _ _ e => Subtype.ext (congrArg Prod.snd (Subtype.ext_iff.mp e))
  exact (mk_le_of_injective hj).trans_lt d.small

def atStage (ht : Tests g i M R) {A : Set T} (p : g.OrderAt A) :
    LiteralSignedStage (g.head (Iio i)) M R where
  earlier := read g (isLowerSet_Iio i) p
  atoms := slice i p.val.2
  small := slice_small i p.val.2
  allowed a ha := ((ht _).1 a).1 (p.property.2 i a ha).1
  together a ha b hb := ((ht _).2 a b).1 ((p.property.2 i a ha).2 b hb)

theorem atStage_le_iff (ht : Tests g i M R) {p q : g.OrderAt (Iic i)} :
    atStage ht p ≤ atStage ht q ↔ p ≤ q := by
  constructor
  · intro h
    refine ⟨h.1.1,h.1.2.1,?_⟩
    rintro ⟨j,a⟩ ha
    rcases (show j ≤ i from q.property.1 _ ha).eq_or_lt with hji | hji
    · subst j
      exact h.2 ha
    · exact (h.1.2.2 (show (j,a) ∈ (atStage ht q).earlier.val.2.entries from ⟨ha,hji⟩)).1
  · intro h
    exact ⟨read_mono g (isLowerSet_Iio i) h,fun _ he => h.2.2 he⟩

theorem atStage_injective (ht : Tests g i M R) :
    Function.Injective (atStage ht (A := Iic i)) := by
  intro p q e
  have earlier := congrArg (fun x => x.earlier.val) e
  have atoms := congrArg (fun x => x.atoms) e
  have hp := congrArg Prod.fst earlier
  have hg := congrArg (fun x => x.2.graph) earlier
  have he := congrArg (fun x => x.2.entries) earlier
  refine Subtype.ext (Prod.ext hp (data_ext hg ?_))
  intro j a
  rcases lt_trichotomy j i with hj|rfl|hj
  · exact ⟨fun h => ((Set.ext_iff.mp he (j,a)).mp ⟨h,hj⟩).1,
      fun h => ((Set.ext_iff.mp he (j,a)).mpr ⟨h,hj⟩).1⟩
  · exact Set.ext_iff.mp atoms a
  · exact ⟨fun h => False.elim (hj.not_ge (p.property.1 _ h)),
      fun h => False.elim (hj.not_ge (q.property.1 _ h))⟩

theorem atStage_surjective (hν : ν.IsRegular) (ht : Tests g i M R) :
    Function.Surjective (atStage ht (A := Iic i)) := by
  intro q
  let p := q.earlier
  let d : Data θ ν := ⟨p.val.2.graph,p.val.2.entries ∪ (Prod.mk i '' q.atoms),
    (mk_union_le _ _).trans_lt (add_lt_of_lt hν.aleph0_le p.val.2.small
      (mk_image_le.trans_lt q.small))⟩
  have dom : ∀ z ∈ d.entries, z.1 ∈ Iic i := by
    rintro z (h|⟨a,_,rfl⟩)
    · exact le_of_lt (show z.1 < i from p.property.1 z h)
    · exact le_refl i
  have early {j : T} (hj : j < i) {a : Atom} :
      (j,a) ∈ d.entries ↔ (j,a) ∈ p.val.2.entries := by
    constructor
    · rintro (h | ⟨b,_,he⟩)
      · exact h
      · exact False.elim (hj.ne (congrArg Prod.fst he.symm))
    · exact Or.inl
  have cur (a : Atom) : (i,a) ∈ d.entries ↔ a ∈ q.atoms := by
    constructor
    · rintro (h|⟨b,h,he⟩)
      · exact False.elim (lt_irrefl i (p.property.1 _ h))
      · exact (show b = a from congrArg Prod.snd he) ▸ h
    · exact fun h => Or.inr ⟨a,h,rfl⟩
  have hc : cut i d = p.val.2 := by
    refine data_ext rfl ?_
    intro j a
    exact ⟨fun h => (early h.2).mp h.1,fun h => ⟨Or.inl h,p.property.1 _ h⟩⟩
  have legal : g.Legal p.val.1 d := by
    intro j a ha
    rcases (show j ≤ i from dom _ ha).eq_or_lt with hj|hj
    · subst j
      rw [hc]
      exact ⟨((ht p).1 a).2 (q.allowed a ((cur a).1 ha)),fun b hb =>
        ((ht p).2 a b).2 (q.together a ((cur a).1 ha) b ((cur b).1 hb))⟩
    · have h := p.property.2 j a ((early hj).1 ha)
      have le : (p.val.1,cut j d) ≤ (p.val.1,cut j p.val.2) :=
        ⟨le_rfl,cut_mono j (show d ≤ p.val.2 from ⟨le_rfl,subset_union_left⟩)⟩
      exact ⟨(g.one j a).lower le h.1,fun b hb =>
        (g.two j a b).lower le (h.2 b ((early hj).1 hb))⟩
  let r : g.OrderAt (Iic i) := ⟨(p.val.1,d),dom,legal⟩
  have he : (atStage ht r).earlier = q.earlier := Subtype.ext (Prod.ext rfl hc)
  have ha : (atStage ht r).atoms = q.atoms := Set.ext cur
  have ext : ∀ a b : LiteralSignedStage (g.head (Iio i)) M R,
      a.earlier = b.earlier → a.atoms = b.atoms → a = b := by
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ e f
    cases e
    cases f
    rfl
  exact ⟨r,ext _ _ he ha⟩

/-- The stage above any proper prefix is order isomorphic to the public
literal signed successor, with precisely its original prefix and atom set. -/
def successor (hν : ν.IsRegular) (ht : Tests g i M R) :
    g.OrderAt (Iic i) ≃o LiteralSignedStage (g.head (Iio i)) M R where
  toEquiv := Equiv.ofBijective (atStage ht) ⟨atStage_injective ht,atStage_surjective hν ht⟩
  map_rel_iff' := atStage_le_iff ht

end MixedSupport.Gate
