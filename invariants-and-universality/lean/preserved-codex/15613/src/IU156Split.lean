module
public import IU156SplitSpan

/-! Corollary 15.6.3. Extend the interval tuples by the identity on
a disjoint set of Λ coordinates and include each copy of the seed
supported on a single new coordinate in the generating family. -/
@[expose] public section
open scoped Cardinal Classical commutatorElement
open Multiplicative
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Split
noncomputable section
section Padding
variable {G X J Y : Type u} [Group G] [Group Y]

private def extend (J : Type u) : (X → G) →* (X ⊕ J → G) where
  toFun f := Sum.elim f (fun _ => 1)
  map_one' := by funext i; cases i <;> rfl
  map_mul' _ _ := by funext i; cases i <;> simp

private theorem extend_inj (J : Type u) : Function.Injective (extend (G := G) (X := X) J) :=
  fun _ _ h => funext fun i => congrFun h (.inl i)

private def copy (X : Type u) (j : J) : G →* (X ⊕ J → G) where
  toFun g i := if i = .inr j then g else 1
  map_one' := by funext i; simp
  map_mul' _ _ := by funext i; split <;> simp_all

private theorem copy_self (X : Type u) (j : J) (g : G) : copy X j g (.inr j) = g := by
  simp [copy]

private theorem padding [Nonempty J] (g : G) (hg : g ≠ 1)
    (e : Y →* (X ⊕ J → G)) (he : Function.Injective e)
    (h : ∀ j x, ∃ y, e y = copy X j x) :
    Cardinal.mk J ≤ Cardinal.mk Y ∧ ∃ s : G →* Y, Function.Injective s := by
  choose d hd using h
  constructor
  · apply Cardinal.mk_le_of_injective (f := fun j => d j g)
    intro j k hjk
    have eq := congrArg e hjk
    change e (d j g) = e (d k g) at eq
    rw [hd,hd] at eq
    by_contra hne
    apply hg
    simpa [copy,hne] using congrFun eq (.inr j)
  · let j := Classical.arbitrary J
    let s : G →* Y := {
      toFun := d j
      map_one' := he (by rw [hd,map_one,map_one])
      map_mul' := fun x y => he (by rw [hd,map_mul,map_mul,hd,hd]) }
    refine ⟨s,?_⟩
    intro x y hxy
    have eq : e (d j x) = e (d j y) := congrArg e hxy
    rw [hd,hd] at eq
    simpa only [copy_self] using congrFun eq (.inr j)

end Padding

variable {K : Type} [Field K] {M V : Type u} [AddCommGroup M] [AddCommGroup V]
  [Module K M] [Module K V]
variable (φ : Multiplicative V →* MulAut (Multiplicative M))

theorem realize {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (hK : Cardinal.lift.{u} (Cardinal.mk K) ≤ c)
    (hM : Cardinal.mk M ≤ c) (hV : Cardinal.mk V ≤ c)
    (hlin : ∀ (v : V) (r : K) (m : M),
      (φ (ofAdd v) (ofAdd (r • m))).toAdd = r • (φ (ofAdd v) (ofAdd m)).toAdd)
    (hf : Small.Fails (Seed φ)) (f : IntervalOrdinal c → IntervalOrdinal c → Bool) :
    ∃ (X : Type u) (T : Submodule K (X → M)) (U : Submodule K (X → V))
      (hi : ∀ v ∈ U, ∀ m ∈ T, act φ v m ∈ T),
      let A := Restricted φ T U hi
      Cardinal.mk A = c ∧ (∃ g : A →* (X → Seed φ), Function.Injective g) ∧
        (∃ g : Seed φ →* A, Function.Injective g) ∧
        ∃ a : IntervalOrdinal c → Fin 5 → A, IntervalRealizes Conjugation.phi Conjugation.psi f a := by
  obtain ⟨q,w,hn⟩ := hf
  let J := IntervalOrdinal c
  have hJ : Cardinal.mk J = c := Cardinal.mk_ord_toType c
  have : Infinite J := Cardinal.infinite_iff.mpr (hc.trans_eq hJ.symm)
  let X := Run f ⊕ J
  let t : J → Fin 5 → X → Seed φ := fun i => extend J ∘ Conjugation.tuple f q w i
  have ht : IntervalRealizes Conjugation.phi Conjugation.psi f t :=
    intervalRealizes_map (fun x => extend J ∘ x)
      (fun b x y => (Conjugation.phi_map _ (extend_inj J) b x y).mpr)
      (fun x y z => (Conjugation.psi_map _ (extend_inj J) x y z).mpr)
      (Conjugation.realize f q w hn)
  let P := Set.range (fun p : J × Seed φ => copy (Run f) p.1 p.2)
  let S := tupleEntries t ∪ P
  have hP : Cardinal.mk P ≤ c :=
    Cardinal.mk_range_le.trans (product_bound hc hJ.le (seed_bound φ hc hM hV))
  have hS : Cardinal.mk S ≤ c := (Cardinal.mk_union_le _ _).trans
    ((add_le_add (tupleEntries_card hc t) hP).trans_eq (Cardinal.add_eq_self hc))
  obtain ⟨T,U,hi,hs,h⟩ := restrict φ hc hK hlin S hS
  let e := embed φ T U hi
  have he : Function.Injective e := embed_injective φ T U hi
  have hq : q ≠ 1 := by intro h'; apply hn; simp [h']
  obtain ⟨hcard,hsplit⟩ := padding q hq e he (fun j x => h _ (.inr ⟨(j,x),rfl⟩))
  refine ⟨X,T,U,hi,le_antisymm hs (hJ.symm.trans_le hcard),⟨e,he⟩,hsplit,?_⟩
  choose a ha using fun i j => h (t i j) (.inl ⟨(i,j),rfl⟩)
  have ha' (i) : e ∘ a i = t i := funext (ha i)
  refine ⟨a,?_,?_⟩
  · intro i j hij
    apply (Conjugation.phi_map e he _ _ _).mp
    rw [ha',ha']
    exact ht.1 hij
  · intro i j k hij hjk hz
    apply (Conjugation.psi_map e he _ _ _).mp
    rw [ha',ha',ha']
    exact ht.2 hij hjk hz

#print axioms realize
end
end IU.Root.Ch17.JointGroups.Boundary.Split
