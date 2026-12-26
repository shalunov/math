import Rich1645
import NamedTensor1645
import NamedLaw1645
import BridgeFit1645
import GroupAmbient1645
import TensorAmbient1645

/-! A single internal host for the global algebra names at each small
guest size. In the tensor case the diagram includes every sort at once. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631 IU1632
open scoped Classical
universe u
variable {B D X I : Type u} [CompleteBooleanAlgebra B] {a κ : Cardinal.{u}}

theorem internalGroup (ha : ℵ₀ ≤ a) (hak : a ≤ κ) (h : a ≤ ℵ₁)
    (hs : #B ≤ κ) (count : #(Val B κ) = κ) (seq : SequenceCoding B κ) (L : Law) :
    ∃ H : GroupName B κ, L.holds ⊤ H ∧ ∀ G : GroupName B a, L.holds ⊤ G →
      ∃ f, G.embedsBy H ⊤ f := by
  obtain ⟨M⟩ := groupAmbient (B := B) a L
  let F : (ULift.{u} Unit → M.X) → M.X := fun _ => 1
  obtain ⟨c,hc⟩ := Rich.exists_palette F ha hak h hs count seq
  refine ⟨c.group,hc.closed.holds M.law,fun G hg => ?_⟩
  choose f hf using M.fits G hg
  let x : Src B a M.X := fun U i => f U (G.clipped i)
  obtain ⟨b⟩ := hc.rows x
  exact ⟨b.send id,b.embeds hc.closed G hg.1 id f hf (fun _ _ => rfl)⟩

namespace Bridge
variable [CommGroup X] [Finite I] {c : Palette B D X κ} {x : Src B a X}
    {F : (I → X) → X} (b : Bridge c x F)

include b in
theorem tensorFit (ha : ℵ₀ ≤ a) (hc : Rich c a F)
    (T : TensorName B I a) (ht : T.Laws ⊤)
    (slot : Option I → Color a → Color a)
    (f : Ultra B → I → Val B a → X) (g : Ultra B → Val B a → X)
    (hf : ∀ U i, SectionMap U (T.input i) (f U i)) (hg : ∀ U, SectionMap U T.output (g U))
    (hop : ∀ U z, T.typed ⊤ z → g U (T.op z) = F fun i => f U i (z i))
    (hin : ∀ U i j, x U (slot (some i) j) = f U i ((T.input i).clipped j))
    (hout : ∀ U j, x U (slot none j) = g U (T.output.clipped j)) :
    T.embeds (c.tensor F) ⊤ := by
  let _ : Nonempty (Color a) := colorNonempty ha
  refine ⟨fun i => b.send (slot (some i)),b.send (slot none),
    fun i => b.embeds hc.closed (T.input i) (ht.inputs i).1 _ (fun U => f U i)
      (fun U => hf U i) (fun U => hin U i),
    b.embeds hc.closed T.output ht.out.1 _ g hg hout,?_⟩
  intro q _ z hz
  refine TG.casesTuple (Equiv.refl (Color a)) q z fun r hr u hu =>
    byPiece r (T.op z) fun p hp j hj => ?_
  have hpq := hp.trans hr
  let t (i : I) := (T.input i).clipped (u i)
  have tm : T.typed ⊤ t := fun i => (T.input i).clipped_mem (ht.inputs i).1 _
  have eq : p ≤ (T.output.clipped j).agree (T.op t) := by
    have h1 := T.output.clipped_eq ht.out.1 (hpq.trans (ht.mem q le_top _ hz)) hj
    have h2 := ht.congr p le_top z t (fun i => hpq.trans (hz i)) (fun i => le_top.trans (tm i))
      (fun i => (T.input i).clipped_eq (ht.inputs i).1 (hpq.trans (hz i))
        (hp.trans (hu i).piece))
    exact Test.trans (h1.trans_eq (Index.agree_symm _ _)) h2
  refine (b.atPiece (slot none) hj).le (Palette.trackOp hc fun i =>
    b.atPiece (slot (some i)) (hp.trans (hu i).piece)) ?_
  apply b.op
  intro U hU
  rw [hout]
  have e1 := ((hg U).eq _ _ (T.output.clipped_mem ht.out.1 j) (ht.mem _ le_top _ tm)).mp
    (U.up eq hU)
  exact e1.trans ((hop U t tm).trans (congrArg F (funext fun i => (hin U i (u i)).symm)))

end Bridge

theorem internalTensor [Finite I] [Nonempty I] (ha : ℵ₀ ≤ a) (hak : a ≤ κ) (h : a ≤ ℵ₁)
    (hs : #B ≤ κ) (count : #(Val B κ) = κ) (seq : SequenceCoding B κ) :
    ∃ H : TensorName B I κ, H.Laws ⊤ ∧ ∀ T : TensorName B I a, T.Laws ⊤ → T.embeds H ⊤ := by
  obtain ⟨M⟩ := tensorAmbient (I := I) (B := B) a
  obtain ⟨c,hc⟩ := Rich.exists_palette M.op ha hak h hs count seq
  refine ⟨c.tensor M.op,Palette.tensorLaws hc M.add,fun T ht => ?_⟩
  choose f g ht' using M.fits T ht
  let _ : Nonempty (Color a) := colorNonempty ha
  have card : #(Option I × Color a) ≤ #(Color a) := by
    rw [mk_prod,lift_id,lift_id,mk_ord_toType]
    exact (mul_le_mul' (mk_le_aleph0.trans ha) le_rfl).trans_eq (mul_eq_self ha)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp card
  let value (U : Ultra B) (z : Option I × Color a) : M.X :=
    match z.1 with
    | none => g U (T.output.clipped z.2)
    | some i => f U i ((T.input i).clipped z.2)
  let x : Src B a M.X := fun U i => value U (Function.invFun e i)
  have atSlot (U) (z) : x U (e z) = value U z :=
    congrArg (value U) (Function.leftInverse_invFun e.injective z)
  obtain ⟨b⟩ := hc.rows x
  exact b.tensorFit ha hc T ht (fun i j => e (i,j)) f g (fun U => (ht' U).1)
    (fun U => (ht' U).2.1) (fun U => (ht' U).2.2) (fun U i j => atSlot U (some i,j))
    (fun U j => atSlot U (none,j))

end IU1645
end
#print axioms IU1645.internalGroup
#print axioms IU1645.Bridge.tensorFit
#print axioms IU1645.internalTensor
