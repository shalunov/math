module
public import IU156SmallPower
public import IU156Split
public import IU156Sharp

/-! Corollary 15.6.3. Apply the interval lower bound to split
restrictions of powers. The finite seeds preserve their exact
exponent and, in characteristic two, both elementary abelian factors. -/
@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Small
open Split Multiplicative
variable {K : Type} [Field K] {M V : Type u} [AddCommGroup M] [AddCommGroup V]
  [Module K M] [Module K V]
variable (φ : Multiplicative V →* MulAut (Multiplicative M))

theorem split_lower_of_restrictions {c d : Cardinal.{u}}
    (hc : c.IsRegular) (huc : ℵ₀ < c) (hb : HypothesisB c d)
    (hK : Cardinal.lift.{u} (Cardinal.mk K) ≤ c) (hM : Cardinal.mk M ≤ c) (hV : Cardinal.mk V ≤ c)
    (hlin : ∀ (v : V) (r : K) (m : M),
      (φ (ofAdd v) (ofAdd (r • m))).toAdd = r • (φ (ofAdd v) (ofAdd m)).toAdd)
    (h3 : Three (Seed φ)) (hf : Fails (Seed φ))
    (P : ∀ G : Type u, [Group G] → Prop)
    (hp : ∀ (X : Type u) (T : Submodule K (X → M)) (U : Submodule K (X → V))
      (hi : ∀ v ∈ U, ∀ m ∈ T, act φ v m ∈ T),
      let A := Restricted φ T U hi
      Three A → Splits A → InPower (Seed φ) A →
        (∃ g : Seed φ →* A, Function.Injective g) → P A) : Lower c d P := by
  obtain ⟨hd,hdc,hlarge,⟨L⟩⟩ := hb
  intro I Y _ hY hcover
  apply lower_from_patterns hc huc hd hdc hlarge L (fun i => Fin 5 → Y i)
    (fun _ => Conjugation.phi) (fun _ => Conjugation.psi)
    (fun i => interval_finite_tuple_card hc.1 (hY i) 5) (fun i => Conjugation.exclusion (Y i))
  intro f
  obtain ⟨X,T,U,hi,hcard,⟨g,hg⟩,hs,a,ha⟩ := Split.realize φ hc.1 hK hM hV hlin hf f
  let A := Restricted φ T U hi
  have hpw : InPower (Seed φ) A := ⟨X,g,hg⟩
  have hsplit : Splits A :=
    ⟨T,U,inferInstance,inferInstance,action φ T U hi,⟨MulEquiv.refl _⟩⟩
  have hA : P A := hp X T U hi (three_of_power h3 hpw hs) hsplit hpw hs
  obtain ⟨i,m,hm⟩ := hcover A hcard hA
  exact ⟨i,_,intervalRealizes_map (fun x => m ∘ x)
    (fun b x y => (Conjugation.phi_map m hm b x y).mpr)
    (fun x y z => (Conjugation.psi_map m hm x y z).mpr) ha⟩

theorem split_lower {c d : Cardinal.{u}} {m : ℕ} (hc : c.IsRegular) (huc : ℵ₀ < c)
    (hb : HypothesisB c d) (hK : Cardinal.lift.{u} (Cardinal.mk K) ≤ c)
    (hM : Cardinal.mk M ≤ c) (hV : Cardinal.mk V ≤ c)
    (hlin : ∀ (v : V) (r : K) (m : M),
      (φ (ofAdd v) (ofAdd (r • m))).toAdd = r • (φ (ofAdd v) (ofAdd m)).toAdd)
    (h3 : Three (Seed φ)) (hf : Fails (Seed φ)) (hm : Exact m (Seed φ)) :
    Lower c d (fun G _ => Three G ∧ Exact m G ∧ InPower (Seed φ) G ∧ Splits G ∧
      ((∀ x : M, x+x=0) → (∀ x : V, x+x=0) → SplitsTwo G)) := by
  apply split_lower_of_restrictions φ hc huc hb hK hM hV hlin h3 hf
  intro X T U hi A ha hs hpw he
  refine ⟨ha,exact_of_power hm hpw he,hpw,hs,?_⟩
  intro hm2 hv2
  exact ⟨T,U,inferInstance,inferInstance,action φ T U hi,
    fun x => Subtype.ext (funext fun i => hm2 (x.val i)),
    fun x => Subtype.ext (funext fun i => hv2 (x.val i)),⟨MulEquiv.refl _⟩⟩

#print axioms split_lower_of_restrictions
#print axioms split_lower
end IU.Root.Ch17.JointGroups.Boundary.Small
