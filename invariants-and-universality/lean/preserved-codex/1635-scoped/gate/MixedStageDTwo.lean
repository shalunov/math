import MixedStrict
import MixedSupportGateDensity

/-! Original-source D₂ at every proper prefix, successor and limit.
Capture is a statement about membership of actual ordinal masks in the
chosen station hulls. All decision, density and cut conclusions are proved.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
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
variable {A : Set (Stage θ)} {U : Type u} [Preorder U]

/-- Every original pair is decided at each station containing its
sources. The decision applies to its image under every further projection. -/
def Witnesses (F : Realization g) (p : g.OrderAt A) : Prop :=
  SourceComplete F p.val.1 p.val.2 ∧
  (∀ u ∈ p.val.2.entries, u.2.targetVertex ∈ p.val.2.graph.vertices) ∧
  ∀ b ≤ p.val.1, ∀ d : V, ∃ q : g.OrderAt A, q.val = (b,vertical F b p.val.2 d) ∧
    ∀ t e x y z w, (t,.image x z) ∈ p.val.2.entries → (t,.image y w) ∈ p.val.2.entries →
      condition b ≤ F.height t e d → x < d → y < d →
      let r := read g (isLowerSet_Iio t) q
      Sign r (F.bit t x y) (p.val.2.graph.edge z w) ∧
      ∀ (Y : Type u) [Preorder Y] (π : Projection Y (g.Before t)),
        (∃ s, π.read s = r) ∧ ∀ s, π.read s = r →
          Sign s (checkedGraphRead (succ ν).ord (succ ν).ord (π.name (F.guest t)) x y)
            (p.val.2.graph.edge z w)

theorem witnesses_of_complete {F : Realization g} {p : g.OrderAt A}
    (hs : SourceComplete F p.val.1 p.val.2)
    (ht : ∀ u ∈ p.val.2.entries, u.2.targetVertex ∈ p.val.2.graph.vertices) :
    Witnesses F p := by
  refine ⟨hs,ht,fun b hb d => ?_⟩
  let q : g.OrderAt A := ⟨(b,vertical F b p.val.2 d),fun a h => p.property.1 a h.1,
    strict hs ht hb d⟩
  refine ⟨q,rfl,?_⟩
  intro t e x y z w hx hy he hx' hy'
  obtain ⟨q',hq',sign⟩ := strict_source hs ht hb hx hy he hx' hy'
  have h : q' = q := Subtype.ext hq'
  subst q'
  refine ⟨sign,?_⟩
  intro Y _ π
  refine ⟨π.onto _,?_⟩
  intro s hs'
  unfold Sign checkedGraphRead
  rw [π.name_edge,← π.pull_compl,π.read_condition,π.read_condition,hs']
  exact sign

/-- D₂ for the complete order on an arbitrary lower set. In a successor
segment the top atom set stays unchanged, including all exclusions. -/
theorem all_stages (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (hCC : g.CC) (F : Realization g) (cap : Captures F)
    (hA : IsLowerSet A) (p : g.OrderAt A) :
    ∃ q ≤ p, Witnesses F q ∧
      ∀ j ∈ upperBounds A, slice j q.val.2 = slice j p.val.2 := by
  obtain ⟨q,hq,hs,ht,top⟩ := sources_dense_top hν hων hGCH hCC F cap hA p
  exact ⟨q,hq,witnesses_of_complete hs ht,top⟩

/-- Lifting from any local stage into the whole product changes no
later atom in that site's iteration. -/
theorem lifted_stages (hν : ν.IsRegular) (hων : ℵ₀ < ν)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (hCC : g.CC) (F : Realization g) (cap : Captures F)
    (π : Projection U g.Full) (p : U) (hA : IsLowerSet A) :
    ∃ q ≤ p, Witnesses F (read g hA (π.read q)) ∧
      ∀ t ∈ upperBounds A, slice t (π.read q).val.2 = slice t (π.read p).val.2 := by
  obtain ⟨s,hs,hw,hsame⟩ := all_stages hν hων hGCH hCC F cap hA (read g hA (π.read p))
  obtain ⟨r,hr,he,hlate⟩ := lift_unchanged g hν hA (subset_univ _) (π.read p) s hs
  obtain ⟨q,hq,heq⟩ := π.lift p r hr
  refine ⟨q,hq,by rw [heq,he]; exact hw,?_⟩
  intro t ht
  rw [heq]
  by_cases hh : t ∈ A
  · rw [← he] at hsame
    have hslice (v : g.Full) : slice t (read g hA v).val.2 = slice t v.val.2 :=
      Set.ext fun _ => ⟨fun h => h.1,fun h => ⟨h,hh⟩⟩
    rw [← hslice r,← hslice (π.read p)]
    exact hsame t ht
  exact Set.ext (hlate t hh)

#print axioms witnesses_of_complete
#print axioms all_stages
#print axioms lifted_stages
end MixedSupport.Gate
