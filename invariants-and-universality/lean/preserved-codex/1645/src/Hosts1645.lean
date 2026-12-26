import Universal1645
import Jump1645

/-! Extend local guests by the checked padding maps before embedding.
The preceding universal host works independently of which weak host
receives the requested table. Thus the receiver in each Coding witness
is constant and the embedding holds on the entire original condition. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {a κ : Cardinal.{u}}

theorem GroupName.embedsBy.compose {G J : GroupName B a} {H : GroupName B κ}
    {p r : B} {f : Val B a → Val B a} {g : Val B a → Val B κ}
    (h : G.embedsBy J p f) (e : J.embedsBy H ⊤ g) (hr : r ≤ p)
    (hG : G.Laws p) (hJ : J.Laws ⊤) : G.embedsBy H r (g ∘ f) := by
  refine ⟨fun q hq x hx => e.1 q le_top _ (h.1 q (hq.trans hr) x hx),?_,?_,?_⟩
  · intro q hq x y hx hy
    have hp := hq.trans hr
    exact (h.2.1 q hp x y hx hy).trans
      (e.2.1 q le_top _ _ (h.1 q hp x hx) (h.1 q hp y hy))
  · intro q hq x y hx hy
    have hp := hq.trans hr
    have hx' := h.1 q hp x hx
    have hy' := h.1 q hp y hy
    exact Test.trans ((e.2.1 q le_top _ _ (h.1 q hp _ (hG.mul_mem _ hp x y hx hy))
      (hJ.mul_mem q le_top _ _ hx' hy')).mp (h.2.2.1 _ hp _ _ hx hy))
        (e.2.2.1 q le_top _ _ hx' hy')
  · exact Test.trans ((e.2.1 r le_top _ _ (h.1 r hr _ (hr.trans hG.unit_mem))
      (le_top.trans hJ.unit_mem)).mp (hr.trans h.2.2.2)) (le_top.trans e.2.2.2)

theorem TensorName.embeds.compose {G J : TensorName B I a} {H : TensorName B I κ}
    {p r : B} (h : G.embeds J p) (e : J.embeds H ⊤) (hr : r ≤ p)
    (hG : G.Laws p) (hJ : J.Laws ⊤) : G.embeds H r := by
  obtain ⟨f,g,hf,hg,hop⟩ := h
  obtain ⟨u,v,hu,hv,hop'⟩ := e
  refine ⟨fun i => u i ∘ f i,v ∘ g,
    fun i => (hf i).compose (hu i) hr (hG.inputs i).1 (hJ.inputs i).1,
    hg.compose hv hr hG.out.1 hJ.out.1,?_⟩
  intro q hq x hx
  have hp := hq.trans hr
  have hf' : J.typed q (fun i => f i (x i)) := fun i => (hf i).1 _ hp _ (hx i)
  exact Test.trans ((hv.2.1 q le_top _ _ (hg.1 q hp _ (hG.mem q hp _ hx))
    (hJ.mem q le_top _ hf')).mp (hop q hp x hx)) (hop' q le_top _ hf')

theorem tensorHost [Finite I] [Nonempty I] (ha : ℵ₀ ≤ a) (hak : a ≤ κ) (h : a ≤ ℵ₁)
    (hs : #B ≤ κ) (count : #(Val B κ) = κ) (seq : SequenceCoding B κ) :
    (weak B I a κ).Coding (tensors B I a κ) := by
  obtain ⟨H,hH,univ⟩ := internalTensor (I := I) ha hak h hs count seq
  let d := Pad.fromLE B ha le_rfl
  intro p
  refine ⟨fun _ => H, fun _ _ => hH.restrict le_top, ?_⟩
  intro q hq _ T ht
  change TensorName B I a at T
  change T.Laws q at ht
  let A := fun x : I → Color a => T.op (fun i => (T.input i).clipped (x i))
  have hj := d.tensor_laws ht
  exact ⟨q,hq,le_rfl,A,trivial,fun _ _ r hr hrq _ =>
    ⟨r,hr,le_rfl,(d.tensor_embeds q T).compose (univ _ hj) hrq ht hj⟩⟩

theorem groupHost (ha : ℵ₀ ≤ a) (hak : a ≤ κ) (h : a ≤ ℵ₁)
    (hs : #B ≤ κ) (count : #(Val B κ) = κ) (seq : SequenceCoding B κ) (L : Law) :
    (weak B (axes.{u} 0) a κ).Coding (groups B a κ L true) := by
  obtain ⟨H,hH,univ⟩ := internalGroup ha hak h hs count seq L
  let d := Pad.fromLE B ha le_rfl
  intro p
  refine ⟨fun _ => H, fun _ _ => hH.restrict le_top, ?_⟩
  intro q hq _ G hg
  change GroupName B a at G
  change L.holds q G at hg
  let A := fun x : axes.{u} 0 → Color a => G.mul (G.clipped (x ⟨0⟩)) (G.clipped (x ⟨1⟩))
  have hj := d.group_holds L hg
  obtain ⟨f,hf⟩ := univ _ hj
  exact ⟨q,hq,le_rfl,A,trivial,fun _ _ r hr hrq _ =>
    ⟨r,hr,le_rfl,f ∘ d.E,(d.group_embeds q G).compose hf hrq hg.1 hj.1⟩⟩

end IU1645
end
#print axioms IU1645.tensorHost
#print axioms IU1645.groupHost
