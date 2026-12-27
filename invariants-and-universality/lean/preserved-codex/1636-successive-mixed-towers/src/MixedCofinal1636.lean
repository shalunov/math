import MixedTower1636

/-! Every local guest embeds into all sufficiently late hosts,
and one bound works for any Λ-indexed family of local guests. -/
noncomputable section
namespace IU.Model1636.Mixed
open Cardinal Order Set IU1631 IU1632 IU1645 EastonGround DeltaCount
variable {B I : Type} [CompleteBooleanAlgebra B]

def EventuallyAll (P : Problem B) (H : T → P.Host) : Prop :=
  ∀ {J : Type}, #J ≤ lam → ∀ p : J → B, ∀ G : J → P.Guest, (∀ j, P.guest (p j) (G j)) →
    ∃ z : T, ∀ i : T, z < i → ∀ j, P.fits (p j) (G j) (H i)

theorem tensor_chain [Finite I] [Nonempty I] (h : IU1635.Hyp lam theta nu) (hs : #B ≤ theta) :
    ∃ H : T → TensorName B I lam, (∀ i, (H i).Laws ⊤) ∧
      (∀ i j, i < j → (H i).embeds (H j) ⊤) ∧ EventuallyAll (tensors B I lam lam) H := by
  obtain ⟨g,hg,hc⟩ := list (tensor_bound (I := I) h hs) (fun x => x.Laws ⊤)
    (tensorWitness h.omega ⊤) recordT
  obtain ⟨H,hh,hf⟩ := increasing (fun x => x.Laws ⊤) (fun x y => x.embeds y ⊤)
    g hg (fun sz => joint h.omega sz)
  refine ⟨H,hh,fun i j hij => (hf i j hij).1,?_⟩
  intro J hj p G hG
  change J → TensorName B I lam at G
  change ∀ j, (G j).Laws (p j) at hG
  let d := Pad.fromLE B h.omega le_rfl
  have ht (j : J) := d.tensor_laws (hG j)
  choose k hk using fun j => hc _ (ht j)
  obtain ⟨z,hz⟩ := bounded hj k
  refine ⟨z,fun i hi j => ?_⟩
  have h₁ := same_tensor (ht j) (hg (k j)) (hk j)
  have h₂ := h₁.compose (hf (k j) i ((hz j).trans_lt hi)).2 le_rfl (ht j) (hg _)
  exact (d.tensor_embeds _ _).compose h₂ le_rfl (hG j) (ht j)

theorem group_chain (h : IU1635.Hyp lam theta nu) (hs : #B ≤ theta) (L : Law) :
    ∃ H : T → GroupName B lam, (∀ i, L.holds ⊤ (H i)) ∧
      (∀ i j, i < j → ∃ f, (H i).embedsBy (H j) ⊤ f) ∧
      EventuallyAll (groups B lam lam L true) H := by
  obtain ⟨g,hg,hc⟩ := list (group_bound h hs) (L.holds ⊤)
    (groupWitness h.omega L ⊤) recordG
  obtain ⟨H,hh,hf⟩ := increasing (L.holds ⊤) (fun x y => ∃ f, x.embedsBy y ⊤ f)
    g hg (fun sz => group_joint sz L)
  refine ⟨H,hh,fun i j hij => (hf i j hij).1,?_⟩
  intro J hj p G hG
  change J → GroupName B lam at G
  change ∀ j, L.holds (p j) (G j) at hG
  let d := Pad.fromLE B h.omega le_rfl
  have ht (j : J) := d.group_holds L (hG j)
  choose k hk using fun j => hc _ (ht j)
  obtain ⟨z,hz⟩ := bounded hj k
  refine ⟨z,fun i hi j => ?_⟩
  have h₁ := records_embed (ht j).1 (hg (k j)).1 (hk j)
  obtain ⟨f,he⟩ := (hf (k j) i ((hz j).trans_lt hi)).2
  have h₂ := h₁.compose he le_rfl (ht j).1 (hg _).1
  exact ⟨_,(d.group_embeds _ _).compose h₂ le_rfl (hG j).1 (ht j).1⟩

end IU.Model1636.Mixed
