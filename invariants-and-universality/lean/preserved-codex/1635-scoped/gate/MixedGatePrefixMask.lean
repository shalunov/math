import MixedSupportGateMask

/-! The mask of an actual source name factors through its original
proper prefix. Its ordinal parameter can therefore be formed before
the stations and the gates at that stage are chosen. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
noncomputable section
universe u
namespace MixedSupport.Gate
open Set Order Cardinal Ordinal EastonGround EastonBV EastonBV.Name LockedRows ShelahActual IU1635
open DeltaCount (Stage)
variable {θ ν : Cardinal.{u}} {g : Gates θ ν}
local notation "T" => Stage θ
local notation "V" => Stage (succ ν)
local notation "Q" => Prep θ ν
local notation "B" => PosetRO Q
local notation "R" => Data θ ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

/-- Only compatibility values between eligible positions enter the
well-founded recursion defining the greedy antichain. -/
theorem Bank.wideGreedy_congr {P U : Type u} [Preorder P] [Preorder U]
    (a b E : U → PosetRO P) (ok : U → Prop)
    (hz : ∀ x, ¬ok x → E x = ⊥)
    (hc : ∀ x y, ok x → ok y → activatedComp a x y = activatedComp b x y) :
    Bank.wideGreedy a E = Bank.wideGreedy b E := by
  let k := Bank.wideOrder U
  unfold Bank.wideGreedy
  funext x
  induction x using (InvImage.wf k wellFounded_lt).induction with
  | h x ih =>
    by_cases hx : ok x
    · rw [greedyActivatedAntichain_step,greedyActivatedAntichain_step k b]
      refine congrArg (fun z : PosetRO P => E x ⊓ zᶜ) ?_
      apply iSup_congr
      intro y
      rw [ih y.val y.property]
      by_cases hy : ok y.val
      · rw [hc _ _ hy hx]
      have e := bot_unique ((greedyActivatedAntichain_eligible k b E y.val).trans_eq (hz _ hy))
      rw [e,bot_inf_eq,bot_inf_eq]
    exact (bot_unique ((greedyActivatedAntichain_eligible k a E x).trans_eq (hz _ hx))).trans
      (bot_unique ((greedyActivatedAntichain_eligible k b E x).trans_eq (hz _ hx))).symm

def BeforeData (t : T) (d : R) : Prop := ∀ z ∈ d.entries, z.1 < t

theorem live_le_cut (g : Gates θ ν) (t : T) (d : R) : g.live d ≤ g.live (cut t d) := by
  apply iSup_le
  intro a
  let p : g.Full := ⟨(a.val,d),fun _ _ => trivial,a.property⟩
  have h : g.Legal a.val (cut t d) := (read g (isLowerSet_Iio t) p).property.2
  exact le_iSup_of_le (⟨a.val,h⟩ : {b : Q // g.Legal b (cut t d)}) le_rfl

/-- Any common earlier refinement still refines both earlier inputs
after discarding all of its entries from t on. -/
theorem activatedComp_cut (g : Gates θ ν) (t : T) (d e : R)
    (hd : BeforeData t d) (he : BeforeData t e) :
    activatedComp g.live d e = activatedComp (fun w => g.live (cut t w)) d e := by
  refine le_antisymm (iSup_mono fun w => live_le_cut g t w.val) ?_
  apply iSup_le
  intro w
  have hw : cut t w.val ≤ d :=
    ⟨w.property.1.1,fun z hz => ⟨w.property.1.2 hz,hd z hz⟩⟩
  have hw' : cut t w.val ≤ e :=
    ⟨w.property.2.1,fun z hz => ⟨w.property.2.2 hz,he z hz⟩⟩
  exact le_iSup_of_le (⟨cut t w.val,hw,hw'⟩ : {u : R // u ≤ d ∧ u ≤ e}) le_rfl

theorem sourceGreedy_cut (F : Realization g) (t : T) (xy : V × V) :
    Bank.wideGreedy g.live (g.mixed_gate (Eligible F t xy)) =
      Bank.wideGreedy (fun d => g.live (cut t d)) (g.mixed_gate (Eligible F t xy)) := by
  refine Bank.wideGreedy_congr _ _ _ (BeforeData t) ?_ (activatedComp_cut g t)
  intro d hn
  apply bot_unique
  apply iSup_le
  intro p
  have he : BeforeData t p.val.val.2 := p.property.2.1
  exact (hn (p.property.1 ▸ he)).elim

theorem sourceMask_cut (F : Realization g) (t : T) (xy : V × V) :
    sourceMask F t xy = Bank.mask (fun d => g.live (cut t d))
      (fun d => Mark F.height (cut t d)) (g.mixed_gate (Eligible F t xy)) := by
  unfold sourceMask Bank.mask
  rw [sourceGreedy_cut]

/-- A set presentation definitionally equal to the original prefix carrier. -/
abbrev beforeSet (g : Gates θ ν) (t : T) : Set (Q × R) :=
  {p | (∀ z ∈ p.2.entries, z.1 ∈ Iio t) ∧ g.Legal p.1 p.2}

/-- The raw proper prefix, formed using only gates indexed in Iio t. -/
def earlierSet (t : T)
    (one : Iio t → ExactAtom V → LowerSet (Q × R))
    (two : Iio t → ExactAtom V → ExactAtom V → LowerSet (Q × R)) : Set (Q × R) :=
  {p | BeforeData t p.2 ∧ ∀ i : Iio t, ∀ a, (i.val,a) ∈ p.2.entries →
    (p.1,cut i.val p.2) ∈ one i a ∧
      ∀ b, (i.val,b) ∈ p.2.entries → (p.1,cut i.val p.2) ∈ two i a b}

theorem beforeSet_eq_earlierSet (g : Gates θ ν) (t : T) :
    beforeSet g t = earlierSet t (fun i => g.one i.val) (fun i => g.two i.val) := by
  ext p
  constructor
  · exact fun h => ⟨h.1,fun i => h.2 i.val⟩
  · exact fun h => ⟨h.1,fun i a ha => h.2 ⟨i,h.1 (i,a) ha⟩ a ha⟩

theorem beforeSet_eq {g' : Gates θ ν} (t : T)
    (one : ∀ i < t, g.one i = g'.one i) (two : ∀ i < t, g.two i = g'.two i) :
    beforeSet g t = beforeSet g' t := by
  have h₁ : (fun i : Iio t => g.one i.val) = (fun i : Iio t => g'.one i.val) :=
    funext fun i => one i.val i.property
  have h₂ : (fun i : Iio t => g.two i.val) = (fun i : Iio t => g'.two i.val) :=
    funext fun i => two i.val i.property
  rw [beforeSet_eq_earlierSet,beforeSet_eq_earlierSet g',h₁,h₂]

/-- All three ingredients are available before stage t. The only order
argument is the set of earlier conditions with its original induced preorder. -/
def prefixLive (t : T) (Z : Set (Q × R)) (d : R) : B :=
  ⨆ a : {a : Q // (a,cut t d) ∈ Z}, condition a.val

def prefixEligible (Z : Set (Q × R)) (b : PosetRO Z) (d : R) : B :=
  ⨆ w : {p : Z // p.val.2 = d ∧ (condition p ≤ b ∨ condition p ≤ bᶜ)}, condition w.val.val.1

def prefixMark (t : T) (H : Iio t → V → V → B) (d : R) (v : V) : B :=
  (⨅ x : d.graph.vertices, by classical exact if x.val < v then (⊤ : B) else ⊥) ⊓
    ⨅ a : (cut t d).entries,
      strictNamedStationCut (H ⟨a.val.1,a.property.2⟩) a.val.2.targetVertex v

def prefixMask (t : T) (Z : Set (Q × R)) (H : Iio t → V → V → B)
    (N : Name (PosetRO Z)) (xy : V × V) : Name B :=
  Bank.mask (prefixLive t Z) (prefixMark t H)
    (prefixEligible Z (checkedGraphRead (succ ν).ord (succ ν).ord N xy.1 xy.2))

theorem prefixLive_eq (g : Gates θ ν) (t : T) :
    prefixLive t (beforeSet g t) = fun d => g.live (cut t d) := by
  funext d
  apply le_antisymm <;> apply iSup_le <;> intro a
  · exact le_iSup_of_le (⟨a.val,a.property.2⟩ : {b : Q // g.Legal b (cut t d)}) le_rfl
  · exact le_iSup_of_le
      (⟨a.val,fun _ h => h.2,a.property⟩ : {b : Q // (b,cut t d) ∈ beforeSet g t}) le_rfl

theorem prefixEligible_eq (F : Realization g) (t : T) (xy : V × V) :
    prefixEligible (beforeSet g t) (F.bit t xy.1 xy.2) = g.mixed_gate (Eligible F t xy) := by
  funext d
  apply le_antisymm <;> apply iSup_le <;> intro w
  · let p : g.Full := ⟨w.val.val,fun _ _ => trivial,w.val.property.2⟩
    have hp : read g (isLowerSet_Iio t) p = w.val := by
      refine Subtype.ext (Prod.ext rfl (data_ext rfl ?_))
      intro i a
      exact ⟨fun h => h.1,fun h => ⟨h,w.val.property.1 _ h⟩⟩
    have e : Eligible F t xy p := by
      refine ⟨w.val.property.1,?_⟩
      dsimp only
      rw [hp]
      exact w.property.2
    exact le_iSup_of_le
      (⟨p,w.property.1,e⟩ : {s : g.Full // s.val.2 = d ∧ Eligible F t xy s}) le_rfl
  · let r := read g (isLowerSet_Iio t) w.val
    have hr : r.val.2 = d := by
      refine Eq.trans ?_ w.property.1
      refine data_ext rfl ?_
      intro i a
      exact ⟨fun h => h.1,fun h => ⟨h,w.property.2.1 _ h⟩⟩
    let b := F.bit t xy.1 xy.2
    exact le_iSup_of_le (⟨r,hr,w.property.2.2⟩ :
      {p : g.Before t // p.val.2 = d ∧ (condition p ≤ b ∨ condition p ≤ bᶜ)}) le_rfl

/-- Literal equality of names. In particular, the well-order of the
alphabet and the membership coefficients in the mask remain unchanged. -/
theorem sourceMask_eq_prefixMask (F : Realization g) (t : T) (xy : V × V) :
    sourceMask F t xy =
      prefixMask t (beforeSet g t) (fun i => F.height i.val) (F.guest t) xy := by
  unfold prefixMask
  rw [sourceMask_cut,prefixLive_eq]
  have e := prefixEligible_eq F t xy
  unfold Realization.bit at e
  rw [e]
  rfl

theorem prefixMask_congr {t : T} {Z Z' : Set (Q × R)}
    {H H' : Iio t → V → V → B} {N : Name (PosetRO Z)} {N' : Name (PosetRO Z')}
    (hZ : Z = Z') (hH : H = H') (hN : HEq N N') :
    prefixMask t Z H N = prefixMask t Z' H' N' := by
  subst Z' H'
  rw [eq_of_heq hN]

/-- Arbitrary new gates and stations from t onward have no effect on
the source mask for the same guest name on the common prefix. -/
theorem sourceMask_congr {g' : Gates θ ν} (F : Realization g) (F' : Realization g') (t : T)
    (one : ∀ i < t, g.one i = g'.one i) (two : ∀ i < t, g.two i = g'.two i)
    (height : ∀ i < t, F.height i = F'.height i) (guest : HEq (F.guest t) (F'.guest t)) :
    sourceMask F t = sourceMask F' t := by
  funext xy
  rw [sourceMask_eq_prefixMask,sourceMask_eq_prefixMask F']
  exact congrFun (prefixMask_congr (t := t)
    (N := F.guest t) (N' := F'.guest t)
    (H := fun i => F.height i.val) (H' := fun i => F'.height i.val)
    (beforeSet_eq t one two) (funext fun i => height i.val i.property) guest) xy

/-- This is callable before a realization at t exists. The parameter
family uses just a proper prefix, its previous heights and its guest. -/
theorem prefix_parameter_chain (hν : ν.IsRegular)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (t : T) (Z : Set (Q × R)) (H : Iio t → V → V → B)
    (N : Name (PosetRO Z)) (base : V) :
    ∃ K : Name B, ∃ M : V → ActualStation K,
      NamedTransitive K ∧
      (∀ e, mem (check (ordPreset (succ ν).ord)) (M e).hull = ⊤) ∧
      (∀ e x y, ordinalTrace L (M e).hull x ⊓ ordinalTrace L (M e).hull y ≤
        mem (prefixMask t Z H N (x,y)) (M e).hull) ∧
      ∃ (I : Type u) (params : I → Name B), ∀ j : V,
        ActualStationExtension K params t j (fun k => M k.val) (M j) :=
  actual_full_stations_with_source_pair_family hν hGCH (prefixMask t Z H N) t base

/-- The prefix construction yields exactly the parameters used by
the strict vertical cut argument on the eventual realization. -/
theorem captures_iff_prefix (F : Realization g) :
    Captures F ↔ ∀ t,
      (∀ e, mem (check (ordPreset (succ ν).ord)) (F.chain t e).hull = ⊤) ∧
      ∀ e x y, ordinalTrace L (F.chain t e).hull x ⊓ ordinalTrace L (F.chain t e).hull y ≤
        mem (prefixMask t (beforeSet g t) (fun i => F.height i.val) (F.guest t) (x,y))
          (F.chain t e).hull := by
  simp only [Captures,sourceMask_eq_prefixMask]

#print axioms beforeSet_eq_earlierSet
#print axioms captures_iff_prefix
#print axioms sourceGreedy_cut
#print axioms sourceMask_cut
#print axioms prefixEligible_eq
#print axioms sourceMask_eq_prefixMask
#print axioms sourceMask_congr
#print axioms prefix_parameter_chain
end MixedSupport.Gate
end
