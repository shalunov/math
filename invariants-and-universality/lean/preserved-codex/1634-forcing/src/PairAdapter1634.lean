import ComparisonEntry1634
import IU1636Successive

/-! Use the projection of the actual pair forcing. The first-stage gate,
host and ladder witnesses are kept fixed throughout. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Finish
open Cardinal Order EastonGround EastonBV IU1631 FaceRead
open IU.Model1636 IU.Model1636.Steps IU.Root.Ch17.JointGroups

variable {P : Type} [Preorder P]

def complete {A B : Type} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    (f : A → B) (hi : ∀ {I : Type} (g : I → A), f (⨅ i, g i) = ⨅ i, f (g i))
    (hs : ∀ {I : Type} (g : I → A), f (⨆ i, g i) = ⨆ i, f (g i)) :
    CompleteLatticeHom A B where
  toFun := f
  map_sInf' := by
    intro s
    rw [sInf_image, sInf_eq_iInf]
    simpa only [iInf_subtype] using hi (fun a : s => a.val)
  map_sSup' := by
    intro s
    rw [sSup_image, sSup_eq_iSup]
    simpa only [iSup_subtype] using hs (fun a : s => a.val)

def inclusion (F : Table P) (e : Roster) :
    CompleteLatticeHom (PosetRO P) (PosetRO (Pair F e)) :=
  complete (pull F e) (fun {_} => pull_iInf F e) (fun {_} => pull_iSup F e)

theorem restrict_pair {F : Table P} {e : Roster} (r : Pair F e) (b : PosetRO P) :
    condition r ≤ inclusion F e b ↔ condition r.base ≤ b :=
  pull_iff r b

theorem inclusion_injective (F : Table P) (e : Roster) :
    Function.Injective (inclusion F e) := by
  intro a b h
  exact le_antisymm (pull_order.mp h.le) (pull_order.mp h.ge)

theorem dense_conditions (h : #P ≤ theta) : DensityLE (PosetRO P) theta := by
  refine ⟨Set.range (@condition P _), mk_range_le.trans h, fun b hb => ?_⟩
  have hn : ∃ p, p ∈ roSet b := by
    by_contra! hn
    exact hb (bot_unique (fun p hp => (hn p hp).elim))
  obtain ⟨p,hp⟩ := hn
  exact ⟨condition p,⟨p,rfl⟩,IU1633.positive p,(condition_le_iff p b).mpr hp⟩

theorem width_conditions (hc : IU1635.CC P lam) : Width (PosetRO P) :=
  fun s hs => lt_succ_iff.mp (ro_cc hc s hs.1 hs.2)

theorem from_data {L : IntervalLadderSystem lam nu} {W : Name (PosetRO P)}
    (hp : IU1635.Preserves P) (hc : IU1635.CC P lam) (hs : #P ≤ theta)
    (hw : ModelData (PosetRO P) L W) : CompositeInput W :=
  ⟨dense_conditions hs, width_conditions hc, hp.1 _ (aleph0_le_aleph 1),
    hw.continuum, hw.test.1, hw.test.2.1, hw.test.2.2.1⟩

/-- The positive model, and the other two endings evaluated at
the very gate whose base embeds into the positive model. -/
theorem at_graph (h : GCH₀) {g : IU1635.Gates theta nu} [Nonempty g.Full]
    {L : IntervalLadderSystem lam nu} (hs : g.Size) (hc : g.Closed) (hcc : g.CC)
    (hu : IU1635.Universal g.Full (succ nu) g.host)
    (hi : Intermediate (PosetRO g.Full) L) :
    ∃ (F : Table g.Full) (e : Roster) (W : Name (PosetRO (Pair F e))),
      Wins F ∧ Function.Surjective e ∧ IU1635.Preserves (Pair F e) ∧
      IU1635.CC (Pair F e) lam ∧ #(Pair F e) ≤ theta ∧ ModelData (PosetRO (Pair F e)) L W ∧
      M3Result ∧ PlainResult ∧ GraphResult g L ∧
      FinalComparison (g := g) (inclusion F e) W := by
  obtain ⟨F,e,hF,he,nt,hp,hchain,hsz,W,hw⟩ := continue_graph h hc hcc hu hi
  have hx := from_data hp hchain hsz hw
  exact ⟨F,e,W,hF,he,hp,hchain,hsz,hw,
    join_at h hs hc hcc hu hi (inclusion F e) (inclusion_injective F e) hx⟩

end IU1634.Finish
