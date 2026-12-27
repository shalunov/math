import OrdinalAxis1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

open Cardinal
abbrev omegaIndex := (ℵ₀ : Cardinal.{u}).ord

def CountableBase (H : FilterOn M Cube.Condition.{u}) (D : WTests.{u}) :=
  dom M omegaIndex ∈ extension H ∧
  ∃ F ∈ extension H, SetFunction (dom M omegaIndex) (read H (Internal.powers D.carrier)) F ∧
    AtOne (extension H) (read H D.unit) (opens H D) (dom M omegaIndex) F

def SequenceData (M : Hull.{u}) (D : WTests.{u}) :=
  ∃ f : N.{u} → Label.{u}, Own M (namedFamilyGraph (ordLabel omegaIndex) (fun i => D.U (f i))) ∧
    (∀ i, Has M (f i)) ∧ ∀ j, ∃ i, Has M i ∧ ∀ x, mem x (D.U (f i)) ≤ mem x (D.U j)

theorem sequence_data : ∀ᶠ M in club, Axis M omegaIndex.{u} ∧
    ∀ D, Own M D → CountableBased D → SequenceData M D := by
  apply (axis omegaIndex).and
  apply IU1794.Extension.diagonal
  intro D
  by_cases b : CountableBased D
  · obtain ⟨s,k⟩ := b.2
    obtain ⟨r⟩ := denumerable_iff.mpr (mk_ord_toType (ℵ₀ : Cardinal.{u}))
    let _ := r
    let e := Denumerable.eqv N.{u}
    let f := fun i => s (e i)
    filter_upwards [own (namedFamilyGraph (ordLabel omegaIndex) (fun i => D.U (f i))),
      each (fun M i => Has M (f i)) (fun i => has (f i)),
      each (fun M i => Has M i) (fun i : N.{u} => has i)] with M o h w _
    refine ⟨f,o,h,fun j => ?_⟩
    obtain ⟨n,g⟩ := k j
    obtain ⟨i,rfl⟩ := e.surjective n
    exact ⟨i,w i,g⟩
  exact Eventually.of_forall fun _ h => (b h).elim

theorem countable_base (l : Linked H m) (d : Local M D) (b : Based D)
    (ax : Axis M omegaIndex) (q : SequenceData M D) (n : Names M D)
    (ac : Access G Label.{u}) (z : AtOne (extension H) (read H D.unit) (opens H D)
      (axisSet M Label.{u}) (read H (graph D.U))) : CountableBase H D := by
  obtain ⟨f,o,h,k⟩ := q
  let j := fun i : N.{u} => (⟨f i,h i⟩ : ids M)
  have e := ordinal_edges l ax (fun i => D.U (f i)) (fun i _ => d.test _ (h i))
  refine ⟨dom_mem l ax,_,inside l o,e.function (dom_spans _ _) (key_distinct l ax)
    (fun i => (l.subsets d.car _ (inside l (d.test _ (h i.val)))).mpr (nb_sub l d b (j i.val))),?_⟩
  intro V hv
  rw [z V hv]
  have r := basis_edges l n ac
  constructor
  · rintro ⟨i,_,Y,p,v⟩
    obtain ⟨a,t⟩ := (r _).mp p
    obtain ⟨u,hu,g⟩ := k a.val
    let w : Trace M omegaIndex.{u}.ToType := ⟨u,hu⟩
    refine ⟨_,(dom_spans _ _).mem w,nb H D (j u),(e _).mpr ⟨w,.refl _⟩,?_⟩
    apply PSet.subset_iff.mpr
    intro x hx
    obtain ⟨y,hy,s,c⟩ := as_name l (d.test _ (h u)) hx
    exact PSet.subset_iff.mp v ((PSet.Mem.congr_right (groundPair_inj t).2).mpr
      ((PSet.Mem.congr_left c).mpr ((member l hy (d.test _ a.property)).mpr (G.mono (g y) s))))
  · rintro ⟨i,_,Y,p,v⟩
    obtain ⟨a,t⟩ := (e _).mp p
    exact ⟨_,(slot_range M).mem (j a.val),Y,(r _).mpr ⟨j a.val,
      pairSet_congr (.refl _) (groundPair_inj t).2⟩,v⟩

end IU1796.OrdinaryGroups
