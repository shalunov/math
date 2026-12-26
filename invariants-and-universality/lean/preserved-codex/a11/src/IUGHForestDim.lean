import IUGHDimension
import IUGHLocal
import IUGHForestBandsA11

/-! Borel dimension one from finite separation index on forests. The
scale for a new layer dominates the earlier component diameter, allowing
an arbitrary earlier monochromatic excursion to collapse to one step. -/
namespace IUA11
open GH Set

namespace Layers
variable {X : Type} {G : SimpleGraph X} {S T : Set X} {r b a : ℕ}

private theorem last_segment (hs : Bound G r S b) {x y : X} (hx : x ∈ T)
    (f : F G r (S ∪ T) x y) :
    F G (2*r + b) T x y ∨
      ∃ t z, F G (2*r + b) T x t ∧ Near G r t z ∧ F G r S z y := by
  induction f with
  | start => exact .inl (.start hx)
  | @step y v _ d hv ih =>
    rcases ih with h|⟨t,z,h,dt,q⟩
    · exact hv.elim (fun e => .inr ⟨y,v,h,d,.start e⟩)
        (fun e => .inl (.step h (near_mono d (by omega)) e))
    · exact hv.elim (fun e => .inr ⟨t,z,h,dt,.step q d e⟩)
        (fun e => .inl (.step h (near_mono (near_add (near_add dt (hs q)) d) (by omega)) e))

theorem merge (hs : Bound G r S b) (ht : Bound G (2*r+b) T a) :
    Bound G r (S ∪ T) ((a+r+b)+(a+r+b)) := by
  intro x y f
  by_cases h : ∃ t ∈ T, F G r (S ∪ T) x t
  · obtain ⟨t,h₀,h₁⟩ := h
    have close (w : X) (e : F G r (S ∪ T) t w) : Near G (a+r+b) t w := by
      rcases last_segment hs h₀ e with h|⟨_,_,h,d,q⟩
      · exact near_mono (ht h) (by omega)
      · exact near_add (near_add (ht h) d) (hs q)
    exact near_add (near_symm (close x h₁.symm)) (close y (h₁.symm.trans f))
  · have all (z : X) (e : F G r (S ∪ T) x z) : F G r S x z := by
      induction e with
      | start hx => exact .start (hx.resolve_right fun ht => h ⟨x,ht,.start hx⟩)
      | @step z u e d hu ih =>
        exact .step ih d (hu.resolve_right fun ht => h ⟨u,ht,.step e d hu⟩)
    exact near_mono (hs (all y f)) (by omega)

variable [MeasurableSpace X] [StandardBorelSpace X] [G.LocallyFinite]

theorem forest_layers (adj : MeasurableSet {p : X × X | G.Adj p.1 p.2})
    (acyc : G.IsAcyclic) (hr : 1 ≤ r) {I : Type} (s : Finset I) :
    ∃ m b : ℕ, 1 ≤ m ∧ ∀ S : I → Set X, (∀ i, MeasurableSet (S i)) →
      (∀ i x, {y | F G m (S i) x y}.Finite) →
      ∃ U : Bool → Set X, (∀ i, MeasurableSet (U i)) ∧
        (∀ i ∈ s, ∀ x ∈ S i, ∃ j, x ∈ U j) ∧ ∀ j, Bound G r (U j) b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,0,le_rfl,fun _ _ _ =>
      ⟨fun _ => ∅, fun _ => MeasurableSet.empty, by simp, ?_⟩⟩
    exact fun _ _ _ f => f.left.elim
  | @insert i s _ ih =>
    obtain ⟨m,b,hm,H⟩ := ih
    let t := 2*r+b
    let a := 4*t
    refine ⟨m+t,(a+r+b)+(a+r+b),by omega,?_⟩
    intro S ms fin
    obtain ⟨U,mu,cu,bu⟩ := H S ms fun j x =>
      (fin j x).subset (fun _ h => h.mono (Subset.refl _) (by omega))
    have hp : 1 ≤ t := by unfold t; omega
    obtain ⟨c,hc⟩ := IUGHForestBands.forest_bands G acyc t hp
    obtain ⟨g,mg,bg⟩ := Local.transfer adj (ms i) (r := t)
      (fun x => (fin i x).subset (fun _ h => h.mono (Subset.refl _) (by omega))) c hc
    refine ⟨fun j => U j ∪ {x ∈ S i | g x = j},
      fun j => (mu j).union ((ms i).inter (measurableSet_eq_fun mg measurable_const)),?_,
      fun j => merge (bu j) (bg j)⟩
    intro k hk x hx
    rcases Finset.mem_insert.mp hk with rfl | h
    · exact ⟨g x,.inr ⟨hx,rfl⟩⟩
    obtain ⟨j,hj⟩ := cu k h x hx
    exact ⟨j,.inl hj⟩
end Layers

theorem forestDim {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {G : SimpleGraph X} [G.LocallyFinite]
    (adj : MeasurableSet {p : X × X | G.Adj p.1 p.2}) (acyc : G.IsAcyclic)
    {I : Type} [Finite I] (asi : ASI G I) : Dim G 1 := by
  intro r hr
  let := Fintype.ofFinite I
  obtain ⟨m,b,hm,h⟩ := Layers.forest_layers adj acyc hr (Finset.univ : Finset I)
  obtain ⟨S,ms,cs,fs⟩ := asi m hm
  obtain ⟨U,mu,cu,bu⟩ := h S ms fs
  let e : Fin 2 → Bool := fun j => decide (j = 1)
  refine ⟨fun j => U (e j), b, fun j => mu _, ?_,fun j => bu _⟩
  intro x
  obtain ⟨i,hi⟩ := cs x
  obtain ⟨j,hj⟩ := cu i (Finset.mem_univ i) x hi
  cases j with
  | false => exact ⟨0,hj⟩
  | true => exact ⟨1,hj⟩

end IUA11
