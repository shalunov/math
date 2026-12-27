import MixedSections1636

/-! Joint embedding for arbitrary integral tensors indexed by a set
of size at most the host bound. The stalk maps for all the sorts and
the operation are retained together, including on smaller conditions. -/
noncomputable section
namespace IU.Model1636.Mixed
open Cardinal IU1631 IU1632 IU1645
open scoped Classical
variable {B X I J : Type} [CompleteBooleanAlgebra B] {κ : Cardinal.{0}}

section
variable [CommGroup X] [Finite I] {F : (I → X) → X} {c : Palette B (Ultra B) X κ}

theorem Presentation.embed (hc : Presentation F c) (hk : ℵ₀ ≤ κ)
    {T : TensorName B I κ} (ht : T.Laws ⊤)
    (f : Ultra B → I → Val B κ → X) (g : Ultra B → Val B κ → X)
    (hf : ∀ U i, SectionMap U (T.input i) (f U i)) (hg : ∀ U, SectionMap U T.output (g U))
    (hop : ∀ U x, T.typed ⊤ x → g U (T.op x) = F fun i => f U i (x i))
    (hi : ∀ i j, c.covered fun U => f U i ((T.input i).clipped j))
    (ho : ∀ j, c.covered fun U => g U (T.output.clipped j)) : T.embeds (c.tensor F) ⊤ := by
  let : Nonempty (Color κ) := colorNonempty hk
  let b := fun i => hc.bridge (fun U j => f U i ((T.input i).clipped j)) (hi i)
  let a := hc.bridge (fun U j => g U (T.output.clipped j)) ho
  refine ⟨fun i => (b i).send id,a.send id,
    fun i => (b i).embeds hc.closed (T.input i) (ht.inputs i).1 id (fun U => f U i)
      (fun U => hf U i) (fun _ _ => rfl),
    a.embeds hc.closed T.output ht.out.1 id g hg (fun _ _ => rfl),?_⟩
  intro q _ x hx
  refine TG.casesTuple (Equiv.refl (Color κ)) q x fun r hr u hu =>
    Bridge.byPiece r (T.op x) fun p hp j hj => ?_
  have hpq := hp.trans hr
  let t (i : I) := (T.input i).clipped (u i)
  have hm : T.typed ⊤ t := fun i => (T.input i).clipped_mem (ht.inputs i).1 _
  have he : p ≤ (T.output.clipped j).agree (T.op t) := by
    have he₁ := T.output.clipped_eq ht.out.1 (hpq.trans (ht.mem q le_top _ hx)) hj
    have he₂ := ht.congr p le_top x t (fun i => hpq.trans (hx i)) (fun i => le_top.trans (hm i))
      (fun i => (T.input i).clipped_eq (ht.inputs i).1 (hpq.trans (hx i))
        (hp.trans (hu i).piece))
    exact Test.trans (he₁.trans_eq (Index.agree_symm _ _)) he₂
  refine (a.atPiece id hj).le (hc.operate fun i =>
    (b i).atPiece id (hp.trans (hu i).piece)) ((hc.stone p).ge.trans (c.v.mono ?_))
  intro U hU
  exact (((hg U).eq _ _ (T.output.clipped_mem ht.out.1 j) (ht.mem _ le_top _ hm)).mp
    (U.up he hU)).trans (hop U t hm)
end

theorem joint [Finite I] [Nonempty I] (hk : ℵ₀ ≤ κ) (hj : #J ≤ κ)
    (T : J → TensorName B I κ) (ht : ∀ j, (T j).Laws ⊤) :
    ∃ H : TensorName B I κ, H.Laws ⊤ ∧ ∀ j, (T j).embeds H ⊤ := by
  obtain ⟨M⟩ := tensorAmbient (I := I) (B := B) κ
  choose f g h using fun j => M.fits (T j) (ht j)
  let gen (k : J × Option I × Color κ) (U : Ultra B) : M.X :=
    match k.2.1 with
    | none => g k.1 U ((T k.1).output.clipped k.2.2)
    | some i => f k.1 U i (((T k.1).input i).clipped k.2.2)
  have sz : #(J × Option I × Color κ) ≤ κ := by
    rw [mk_prod,lift_id,lift_id,mk_prod,lift_id,lift_id,mk_ord_toType]
    exact (mul_le_mul' hj ((mul_le_mul' (mk_le_aleph0.trans hk) le_rfl).trans_eq
      (mul_eq_self hk))).trans_eq (mul_eq_self hk)
  obtain ⟨c,hc,hgen⟩ := close hk sz M.op gen
  exact ⟨c.tensor M.op,hc.laws M.add,fun j => hc.embed hk (ht j) (f j) (g j)
    (fun U => (h j U).1) (fun U => (h j U).2.1) (fun U => (h j U).2.2)
    (fun i l => hgen (j,some i,l)) (fun l => hgen (j,none,l))⟩

end IU.Model1636.Mixed
