import MixedCofinal1636

/-! Composition with a locally typed middle object. This allows
one later stage to absorb a short list even when the listed hosts
are required to satisfy their laws only below p. -/
noncomputable section
namespace IU.Model1636.Mixed
open Cardinal Order Set IU1631 IU1632 IU1645 EastonGround DeltaCount
variable {B I : Type} [CompleteBooleanAlgebra B] {r p : B}

theorem through_group {G K H : GroupName B lam} {f g : Pt B → Pt B}
    (hf : G.embedsBy K r f) (hg : K.embedsBy H p g) (hr : r ≤ p)
    (hG : G.Laws r) (hK : K.Laws p) : G.embedsBy H r (g ∘ f) := by
  refine ⟨fun q hq x hx => hg.1 q (hq.trans hr) _ (hf.1 q hq x hx),?_,?_,?_⟩
  · intro q hq x y hx hy
    exact (hf.2.1 q hq x y hx hy).trans
      (hg.2.1 q (hq.trans hr) _ _ (hf.1 q hq x hx) (hf.1 q hq y hy))
  · intro q hq x y hx hy
    have h := hq.trans hr
    have hm := hf.1 q hq _ (hG.mul_mem q hq x y hx hy)
    have hn := hK.mul_mem q h _ _ (hf.1 q hq x hx) (hf.1 q hq y hy)
    exact Test.trans ((hg.2.1 q h _ _ hm hn).mp (hf.2.2.1 q hq x y hx hy))
      (hg.2.2.1 q h _ _ (hf.1 q hq x hx) (hf.1 q hq y hy))
  · exact Test.trans ((hg.2.1 r hr _ _ (hf.1 r le_rfl _ hG.unit_mem)
      (hr.trans hK.unit_mem)).mp hf.2.2.2) (hr.trans hg.2.2.2)

theorem through_tensor {G K H : TensorName B I lam}
    (hf : G.embeds K r) (hg : K.embeds H p) (hr : r ≤ p)
    (hG : G.Laws r) (hK : K.Laws p) : G.embeds H r := by
  obtain ⟨f,t,hi,ho,hop⟩ := hf
  obtain ⟨g,w,hj,hu,hval⟩ := hg
  refine ⟨fun i => g i ∘ f i,w ∘ t,
    fun i => through_group (hi i) (hj i) hr (hG.inputs i).1 (hK.inputs i).1,
    through_group ho hu hr hG.out.1 hK.out.1,?_⟩
  intro q hq x hx
  have h := hq.trans hr
  have hm : K.typed q (fun i => f i (x i)) := fun i => (hi i).1 q hq _ (hx i)
  exact Test.trans ((hu.2.1 q h _ _ (ho.1 q hq _ (hG.mem q hq _ hx))
    (hK.mem q h _ hm)).mp (hop q hq x hx)) (hval q h _ hm)

/-- The stage sequence is cofinal even for local covers. -/
structure Absorbs (P : Problem B) (H : T → P.Host) : Prop where
  host : ∀ i p, P.host p (H i)
  covers : EventuallyAll P H
  restrict : ∀ {q r : B} {G : P.Guest}, r ≤ q → P.guest q G → P.guest r G
  exists_guest : ∀ p, ∃ G, P.guest p G
  localize : ∀ {J : Type}, #J ≤ lam → ∀ p : B, ∀ K : J → P.Host, (∀ j, P.host p (K j)) →
    ∃ z : T, ∀ i : T, z < i → ∀ j, ∀ r ≤ p, ∀ G, P.guest r G →
      P.fits r G (K j) → P.fits r G (H i)

theorem tensor_absorbs {H : T → TensorName B I lam} (hh : ∀ i, (H i).Laws ⊤)
    (he : EventuallyAll (tensors B I lam lam) H) : Absorbs (tensors B I lam lam) H := by
  refine ⟨fun i _ => (hh i).restrict le_top,he,
    fun {_ _ _} hr (hg : TensorName.Laws _ _) => hg.restrict hr,
    fun p => tensorWitness uncountable_lam.le p,?_⟩
  intro J hj p K hk
  obtain ⟨z,hz⟩ := he hj (fun _ => p) K hk
  exact ⟨z,fun i hi j _ hr _ hG h => through_tensor h (hz i hi j) hr hG (hk j)⟩

theorem group_absorbs {L : Law} {H : T → GroupName B lam} (hh : ∀ i, L.holds ⊤ (H i))
    (he : EventuallyAll (groups B lam lam L true) H) : Absorbs (groups B lam lam L true) H := by
  refine ⟨fun i _ => (hh i).restrict le_top,he,
    fun {_ _ _} hr (hg : L.holds _ _) => hg.restrict hr,
    fun p => groupWitness uncountable_lam.le L p,?_⟩
  intro J hj p K hk
  obtain ⟨z,hz⟩ := he hj (fun _ => p) K hk
  refine ⟨z,fun i hi j r hr G hG h => ?_⟩
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := hz i hi j
  have ha : L.holds r G := hG
  have hb : L.holds p (K j) := hk j
  exact ⟨_,through_group hf hg hr ha.1 hb.1⟩

end IU.Model1636.Mixed
