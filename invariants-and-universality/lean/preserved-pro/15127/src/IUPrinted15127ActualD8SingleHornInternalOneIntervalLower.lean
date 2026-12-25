import IUPrinted15127ActualD8BoundedGeneratedGuestAndExactMaskReadback
import IUPrinted15127InternalClassDefinitions

/-! Actual guests in the printed equational variety plus the exact
one Horn law, and the public one-interval lower bound applied to them.
The forcing/model-existence premise remains the original ladder input. -/

open scoped Cardinal

namespace InvariantsUniversality.OneHornD8

open IU.Root.Ch17.JointGroups

universe u
noncomputable section

variable {X : Type u} [LinearOrder X] (f : X→X→Bool)

def actualD8RunGuestEvaluation (q : ActualZeroRunCoordinates f) :
    (actualD8RunGuestGroup f) →* ActualD8 :=
  { toFun := fun x => x.val q, map_one' := rfl, map_mul' := fun _ _ => rfl }

theorem actualD8RunGuest_satisfies_group_identities :
    SatisfiesActualD8GroupIdentities (actualD8RunGuestGroup f) := by
  intro n w hW v
  apply Subtype.ext
  funext q
  let e := actualD8RunGuestEvaluation f q
  change e (FreeGroup.lift v w)=1
  have hMap : e (FreeGroup.lift v w) = FreeGroup.lift (e ∘ v) w := by
    apply FreeGroup.lift_unique (f:=e ∘ v) (e.comp (FreeGroup.lift v))
    intro i
    simp only [MonoidHom.comp_apply,FreeGroup.lift_apply_of,Function.comp_apply]
  exact hMap.trans (hW (e ∘ v))

theorem actualD8RunGuest_satisfies_Horn :
    SatisfiesActualElevenMaskHorn (actualD8RunGuestGroup f) := by
  intro F hF
  change F.e .D=F.e .Dprime
  apply Subtype.ext
  funext q
  let e := actualD8RunGuestEvaluation f q
  let R : OriginalMaskFrame ActualD8 :=
    ⟨e F.a,e F.b,fun i=>e (F.x i),fun i=>e (F.y i)⟩
  obtain ⟨hg,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hF
  have hGuard : R.Guards := by
    intro i
    exact ⟨congrArg e (hg i).1,congrArg e (hg i).2.1,congrArg e (hg i).2.2⟩
  exact actualD8_satisfies_original_eleven_mask_Horn R
    ⟨hGuard,congrArg e h₁,congrArg e h₂,congrArg e h₃,congrArg e h₄,
      congrArg e h₅,congrArg e h₆,congrArg e h₇⟩

def actualD8RunGuest : ActualD8HornCarrier.{u} where
  Carrier := actualD8RunGuestGroup f
  originalIdentities := actualD8RunGuest_satisfies_group_identities f
  originalHorn := actualD8RunGuest_satisfies_Horn f

theorem intervalMaskPacket_card_le {G : Type u} [Group G] (κ : Cardinal.{u})
    (hκ : Cardinal.aleph0≤κ) (hG : #G≤κ) :
    #(IntervalMaskPacket G)≤κ := by
  let e : IntervalMaskPacket G ≃ (G×G)×(Fin 9→G×G) :=
    ⟨fun p=>(p.refs,p.slots),fun p=>⟨p.1,p.2⟩,fun _=>rfl,fun _=>rfl⟩
  have hPair : #(G×G)≤κ := by
    simp only [Cardinal.mk_prod,Cardinal.lift_id]
    exact Cardinal.mul_le_of_le hκ hG hG
  calc
    #(IntervalMaskPacket G) = #((G×G)×(Fin 9→G×G)) := Cardinal.mk_congr e
    _ = #(G×G) * #(Fin 9→G×G) := by simp only [Cardinal.mk_prod,Cardinal.lift_id]
    _ ≤ κ := Cardinal.mul_le_of_le hκ hPair (interval_finite_tuple_card hκ hPair 9)

/-- Actual use of the checked one-interval lemma. Every guest is the
explicit bounded subgroup above; H can be any roster in the printed
internal class, not merely a roster of Boolean powers. -/
theorem actualD8_single_Horn_one_interval_lower {κ ν : Cardinal.{u}}
    (hκ : κ.IsRegular) (huc : Cardinal.aleph0<κ)
    (hν : Cardinal.aleph0≤ν) (hνκ : ν<κ) (hlarge : κ<2^ν)
    (L : IntervalLadderSystem κ ν) {J : Type u} (H : J→ActualD8HornCarrier.{u})
    (hCover : ActualD8HornCoverFamily κ H) :
    2^ν≤#J := by
  let V := IntervalOrdinal κ
  let A := V→V→Bool
  let P (f : A) := IntervalMaskPacket (actualD8RunGuest f).Carrier
  let Q (j : J) := IntervalMaskPacket (H j).Carrier
  let R (f : A) (j : J) :=
    ∃ e : (actualD8RunGuest f).Carrier →* (H j).Carrier,Function.Injective e
  have hV : #V=κ := Cardinal.mk_ord_toType κ
  have hn : 2^ν≤#(Set.univ : Set J) :=
    one_interval hκ huc hν hνκ hlarge L P Q
      (fun _=>IntervalMaskPacket.phi) (fun _=>IntervalMaskPacket.psi)
      (fun _=>IntervalMaskPacket.phi) (fun _=>IntervalMaskPacket.psi)
      R Set.univ
      (fun j _=>intervalMaskPacket_card_le κ huc.le (hCover.1 j))
      (fun j _=>IntervalMaskPacket.original_horn_yields_actual_interval_exclusion (H j).originalHorn)
      (fun f=>⟨f,actualD8RunGuestPacket f,actualD8RunGuestPackets_realize f⟩)
      (by
        intro f j hj
        obtain ⟨e,he⟩ := hj
        exact ⟨IntervalMaskPacket.mapPacket e,
          fun b _ _ h=>IntervalMaskPacket.intervalPhi_preserved e b h,
          fun _ _ _ h=>IntervalMaskPacket.intervalPsi_preserved e he h⟩)
      (by
        intro f
        obtain ⟨j,e,he⟩ := hCover.2 (actualD8RunGuest f)
          (actualD8RunGuestGroup_card_le f κ huc.le hV.le)
        exact ⟨j,Set.mem_univ _,e,he⟩)
  simpa only [Cardinal.mk_univ] using hn

end
end InvariantsUniversality.OneHornD8

#print axioms InvariantsUniversality.OneHornD8.actualD8_single_Horn_one_interval_lower
