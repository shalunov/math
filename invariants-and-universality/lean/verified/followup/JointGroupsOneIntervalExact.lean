module
public import JointGroupsOliveAddressedExact

@[expose] public section
open scoped Classical Cardinal
open Cardinal Ordinal Order
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def intervalAddressedPhi {X Y : Type u} (e : Y ↪ X) (phi : Bool → Y → Y → Prop)
    (b : Bool) (x z : X) : Prop :=
  ∃ y w : Y, e y = x ∧ e w = z ∧ phi b y w

def intervalAddressedPsi {X Y : Type u} (e : Y ↪ X) (psi : Y → Y → Y → Prop)
    (x z d : X) : Prop :=
  ∃ y w v : Y, e y = x ∧ e w = z ∧ e v = d ∧ psi y w v

theorem intervalAddressedExclusion {X Y : Type u} (e : Y ↪ X)
    {phi : Bool → Y → Y → Prop} {psi : Y → Y → Y → Prop} (hex : IntervalExclusion phi psi) :
    IntervalExclusion (intervalAddressedPhi e phi) (intervalAddressedPsi e psi) := by
  intro a b c d h₀ h₁ h₂ h₃
  obtain ⟨x,y,ha,hb,h₀⟩ := h₀
  obtain ⟨y',z,hb',hc,h₁⟩ := h₁
  obtain ⟨y'',w,hb'',hd,h₂⟩ := h₂
  obtain ⟨x',z',w',ha',hc',hd',h₃⟩ := h₃
  have hy' := e.injective (hb'.trans hb.symm)
  have hy'' := e.injective (hb''.trans hb.symm)
  have hx' := e.injective (ha'.trans ha.symm)
  have hz' := e.injective (hc'.trans hc.symm)
  have hw' := e.injective (hd'.trans hd.symm)
  subst y'; subst y''; subst x'; subst z'; subst w'
  exact hex _ _ _ _ h₀ h₁ h₂ h₃

theorem intervalRealizes_map {X A B : Type u} [LinearOrder X]
    {phi : Bool → A → A → Prop} {psi : A → A → A → Prop}
    {phi' : Bool → B → B → Prop} {psi' : B → B → B → Prop} (e : A → B)
    (hφ : ∀ b x y, phi b x y → phi' b (e x) (e y))
    (hψ : ∀ x y z, psi x y z → psi' (e x) (e y) (e z))
    {f : X → X → Bool} {a : X → A} (h : IntervalRealizes phi psi f a) :
    IntervalRealizes phi' psi' f (e ∘ a) :=
  ⟨fun _ _ hij => hφ _ _ _ (h.1 hij),fun _ _ _ hij hjk hz => hψ _ _ _ (h.2 hij hjk hz)⟩

/-- Lemma 15.6.2 (uni:interval), arbitrary guest objects, arbitrary ambient host objects,
    and their actual tuple tests. No constraint is imposed on the ambient hosts except the
    shared Horn exclusion and the cardinal bound on fixed-arity tuple sets. -/
theorem one_interval {c d : Cardinal.{u}} (hc : c.IsRegular)
    (huc : ℵ₀ < c) (hd : ℵ₀ ≤ d) (hdc : d < c) (hlarge : c < 2 ^ d) (L : IntervalLadderSystem c d)
    {Guest Host : Type u} (X : Guest → Type u) (Y : Host → Type u)
    (φ : ∀ G, Bool → X G → X G → Prop) (ψ : ∀ G, X G → X G → X G → Prop)
    (Φ : ∀ H, Bool → Y H → Y H → Prop) (Ψ : ∀ H, Y H → Y H → Y H → Prop)
    (R : Guest → Host → Prop) (F : Set Host)
    (hHost : ∀ H ∈ F, Cardinal.mk (Y H) ≤ c)
    (hex : ∀ H ∈ F, IntervalExclusion (Φ H) (Ψ H))
    (hPattern : ∀ f : IntervalOrdinal c → IntervalOrdinal c → Bool,
      ∃ G, ∃ a : IntervalOrdinal c → X G, IntervalRealizes (φ G) (ψ G) f a)
    (hReads : ∀ G H, R G H → ∃ m : X G → Y H,
      (∀ b x y, φ G b x y → Φ H b (m x) (m y)) ∧
      (∀ x y z, ψ G x y z → Ψ H (m x) (m y) (m z)))
    (hCovers : ∀ G, ∃ H ∈ F, R G H) :
    2 ^ d ≤ Cardinal.mk F := by
  let e (H : F) : Y H.val ↪ IntervalOrdinal c := Classical.choice
    ((Cardinal.le_def _ _).mp ((hHost H.val H.property).trans_eq (Cardinal.mk_ord_toType c).symm))
  let p (H : F) := intervalAddressedPhi (e H) (Φ H.val)
  let q (H : F) := intervalAddressedPsi (e H) (Ψ H.val)
  apply one_interval_for_addressed_hosts hc huc hd hdc hlarge L p q
    (fun H => intervalAddressedExclusion (e H) (hex H.val H.property))
  intro f
  obtain ⟨G,a,ha⟩ := hPattern f
  obtain ⟨H,hF,hR⟩ := hCovers G
  obtain ⟨m,hmφ,hmψ⟩ := hReads G H hR
  let H' : F := ⟨H,hF⟩
  have hh := intervalRealizes_map m hmφ hmψ ha
  exact ⟨H',_,intervalRealizes_map (e H')
    (fun _ x y h => ⟨x,y,rfl,rfl,h⟩) (fun x y z h => ⟨x,y,z,rfl,rfl,rfl,h⟩) hh⟩

theorem interval_finite_tuple_card {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) {A : Type u}
    (hA : Cardinal.mk A ≤ c) (n : ℕ) : Cardinal.mk (Fin n → A) ≤ c := by
  rw [Cardinal.mk_arrow,Cardinal.lift_uzero,Cardinal.mk_fin,Cardinal.lift_natCast]
  refine (Cardinal.power_le_power_right hA).trans ?_
  induction n with
  | zero =>
    rw [Nat.cast_zero,power_zero]
    exact Cardinal.one_le_aleph0.trans hc
  | succ n ih =>
    rw [Nat.cast_succ,Cardinal.power_add,Cardinal.power_one]
    exact (mul_le_mul' ih le_rfl).trans_eq (Cardinal.mul_eq_self hc)

def IntervalRowTable (X : Type u) [LinearOrder X] := (j : X) → Set.Iio j → Bool

def IntervalRowRealizes {X Y : Type u} [LinearOrder X] (phi : Bool → Y → Y → Prop)
    (psi : Y → Y → Y → Prop) (f : IntervalRowTable X) (a : X → Y) : Prop :=
  (∀ i j (h : i < j), phi (f j ⟨i,h⟩) (a i) (a j)) ∧
  (∀ i j k, i < j → ∀ hjk : j < k,
    (∀ t (ht : t ∈ Set.Icc i j), f k ⟨t,ht.2.trans_lt hjk⟩ = false) → psi (a i) (a j) (a k))

theorem intervalRowRealizes_square {X Y : Type u} [LinearOrder X]
    {phi : Bool → Y → Y → Prop} {psi : Y → Y → Y → Prop} {f : X → X → Bool} {a : X → Y}
    (h : IntervalRowRealizes phi psi (fun j i => f i.val j) a) :
    IntervalRealizes phi psi f a :=
  ⟨fun i j hij => h.1 i j hij,fun i j k hij hjk hz => h.2 i j k hij hjk hz⟩

/-- Literal finite-tuple and triangular-row version of the numbered lemma. Sizes refer to the
    actual guest and host carriers; all eligible guest structures must be covered. -/
theorem one_interval_finite_tuples {c d : Cardinal.{u}} (hc : c.IsRegular)
    (huc : ℵ₀ < c) (hd : ℵ₀ ≤ d) (hdc : d < c) (hlarge : c < 2 ^ d) (L : IntervalLadderSystem c d)
    {Guest Host : Type u} (X : Guest → Type u) (Y : Host → Type u) (n : ℕ)
    (φ : ∀ G, Bool → (Fin n → X G) → (Fin n → X G) → Prop)
    (ψ : ∀ G, (Fin n → X G) → (Fin n → X G) → (Fin n → X G) → Prop)
    (Φ : ∀ H, Bool → (Fin n → Y H) → (Fin n → Y H) → Prop)
    (Ψ : ∀ H, (Fin n → Y H) → (Fin n → Y H) → (Fin n → Y H) → Prop)
    (R : Guest → Host → Prop) (F : Set Host)
    (hHost : ∀ H ∈ F, Cardinal.mk (Y H) ≤ c)
    (hex : ∀ H ∈ F, IntervalExclusion (Φ H) (Ψ H))
    (hPattern : ∀ f : IntervalRowTable (IntervalOrdinal c),
      ∃ G, Cardinal.mk (X G) ≤ c ∧
        ∃ a : IntervalOrdinal c → Fin n → X G, IntervalRowRealizes (φ G) (ψ G) f a)
    (hReads : ∀ G H, R G H → ∃ m : X G ↪ Y H,
      (∀ b (x y : Fin n → X G), φ G b x y → Φ H b (m ∘ x) (m ∘ y)) ∧
      (∀ (x y z : Fin n → X G), ψ G x y z → Ψ H (m ∘ x) (m ∘ y) (m ∘ z)))
    (hCovers : ∀ G, Cardinal.mk (X G) ≤ c → ∃ H ∈ F, R G H) :
    2 ^ d ≤ Cardinal.mk F := by
  let A := {G : Guest // Cardinal.mk (X G) ≤ c}
  exact one_interval hc huc hd hdc hlarge L
    (fun (G : A) => Fin n → X G.val) (fun H => Fin n → Y H)
    (fun G => φ G.val) (fun G => ψ G.val) Φ Ψ (fun G H => R G.val H) F
    (fun H h => interval_finite_tuple_card hc.1 (hHost H h) n) hex
    (fun f => by
      obtain ⟨G,hG,a,ha⟩ := hPattern (fun j i => f i.val j)
      exact ⟨⟨G,hG⟩,a,intervalRowRealizes_square ha⟩)
    (fun G H h => by
      obtain ⟨m,hφ,hψ⟩ := hReads G.val H h
      exact ⟨fun a => m ∘ a,hφ,hψ⟩)
    (fun G => hCovers G.val G.property)

#print axioms one_interval_finite_tuples
#print axioms one_interval
#print axioms interval_finite_tuple_card
end
end IU.Root.Ch17.JointGroups
