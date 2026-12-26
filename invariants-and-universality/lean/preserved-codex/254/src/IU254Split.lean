import IU254Bank
import IU254Path

open Set Filter Function TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.LeastSupports.IdealField

/-- At the next bit, omit a slot outside the finite support of the
old columns, and pass the rank tests down to the reduced base. Apply
the simultaneous split and stabilize the one target shared by all
columns. The next cap protects this mark at every later split. -/
theorem next_level {J : Set ℕ} (hJ : J = {0} ∨ J = univ)
    {Y : Type} [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {I : CellBase J → Set (Set Y)} (hi : SigmaIdealField I) (hb : BorelPositivity.{0} I)
    (hc : ∀ x, BorelCCC I x) (hinv : ∀ x y, sameP x y → I x = I y)
    {W : Set ((CellBase J × Y) × Witness)} (e : ℕ ≃ (J × ℕ) × ℕ) (n : ℕ)
    (l : Level I W) :
    ∃ (l' : Level I W) (s : SlotIndex J) (k : ℕ),
      s.1 = (e n).1 ∧ max n l.cap ≤ s.2.1 ∧ s.2.1 ≤ k ∧ l'.cap = k+1 ∧
      l'.base ⊆ l.base ∧ l'.target ⊆ l.target ∧
      (∀ y ∈ l'.target, ∀ z ∈ l'.target, dist y z < 1 / ((n:ℝ)+1)) ∧
      (∀ d ∈ l'.base, slotShift s d.2 s.1 k = true) ∧
      (∀ x, ∃ i, l'.word (l'.idx x) = child (l.word (l.idx x)) i) ∧
      ∀ d x i j, l'.cols d (l'.idx x) i j = Bool.xor (l.cols d (l.idx x) i j)
        (if x (e n).1 (e n).2 then slotShift s d.2 i j else false) := by
  classical
  let _ := l.fin
  obtain ⟨s,hs,ht,hfresh,A,hA,hne,hsub,hst⟩ :=
    fresh_box (e n).1 (max n l.cap) l.used l.clopen.isOpen l.ne
  let cols (d : Reduced s) := l.cols (pack s (d,fun _ => false))
  have ccols (i : l.ι) : Continuous (fun d => cols d i) :=
    (l.cont i).comp ((pack s).continuous.comp (continuous_id.prodMk continuous_const))
  have hread (d : Reduced s) (t : Shift) : l.cols (pack s (d,t)) = cols d := by
    apply l.ignore (pack s (d,t)) (pack s (d,fun _ => false)) rfl
    intro j hj
    have hjs : j ≠ s := fun h => hfresh (h ▸ hj)
    exact (pack_other s d t ⟨j,hjs⟩).trans (pack_other s d (fun _ => false) ⟨j,hjs⟩).symm
  have he : l.cols = cols ∘ redact s := by
    funext q
    obtain ⟨⟨d,t⟩,rfl⟩ := (pack s).surjective q
    rw [comp_apply,redact_pack,hread]
  let S (_ : Fin 1) := (Finset.univ : Finset l.ι)
  let U (_ : Fin 1) := l.target
  let p (_ : Fin 1) := l.word
  have hU (j : Fin 1) : IsOpen (U j) := l.opened
  have hsplit (a : Ordinal.{0}) (ha : (Iio a).Countable) :
      ¬ IsMeagre (redact s ⁻¹' A ∩ {d | ∀ j, patch W l.cols S U p a j d ∩
        patch W l.cols S U p a j (slotTranslate s d) ∉ I d.1}) := by
    rw [he]
    apply bank_split s hJ hi hb hc hinv ccols hU hA hne hst ha
    have hp := (tendsto_residual_of_isOpenMap (pack s).continuous (pack s).isOpenMap).eventually
      (l.pos a ha)
    have hq : ∀ᶠ d in residual (Reduced s), ∀ᶠ t in residual Shift,
        pack s (d,t) ∈ l.base → {y | y ∈ l.target ∧
          ∀ i, (l.cols (pack s (d,t)) i,y) ∈ stage W a (l.word i)} ∉ I (pack s (d,t)).1 :=
      TauCeti.eventually_eventually_left_of_mem_residual hp
    filter_upwards [hq] with d hd
    intro hdA j
    obtain ⟨t,ht⟩ := (dense_of_mem_residual hd).nonempty
    have hbase : pack s (d,t) ∈ l.base := hsub (by rwa [mem_preimage,redact_pack])
    simpa only [patch,S,U,p,Finset.mem_univ,true_implies,hread,pack_base] using ht hbase
  have hε : 0 < 1 / ((n:ℝ)+1) :=
    one_div_pos.2 (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
  obtain ⟨T,f,C,k,hT,hC,hCne,hCA,hk,hmark,_,hgen⟩ :=
    marked_refinement s hi hb l.cont hU (hA.isOpen.preimage (continuous_redact s)) hsplit hε
  have hpos (a : Ordinal.{0}) (ha : (Iio a).Countable) :
      ∀ᶠ d in residual (Parameters J), d ∈ C →
        {y | y ∈ T 0 ∧ ∀ i : l.ι × Bool, (doubleColumns s l.cols d i,y) ∈
          stage W a (child (l.word i.1) (f 0 i))} ∉ I d.1 := by
    filter_upwards [hgen a ha] with d hd
    intro hdC
    simpa only [patch,doubleRoster,S,p,Finset.mem_product,Finset.mem_univ,and_self,true_implies]
      using hd hdC 0
  obtain ⟨hTo,hcl,hdiam⟩ := hT 0
  have hCB : C ⊆ l.base := hCA.trans hsub
  obtain ⟨l',hbase,htgt,hcap,hword,hrec⟩ :=
    advance_level l e n s hs ht hfresh C hC hCne hCB k hk hmark (T 0) hTo hcl hdiam (f 0) hpos
  refine ⟨l',s,k,hs,ht,hk,hcap,?_,?_,?_,?_,hword,hrec⟩
  · rwa [hbase]
  · rw [htgt]
    exact subset_closure.trans hcl
  · rwa [htgt]
  · rwa [hbase]

#print axioms next_level

end InvariantsUniversality.LeastSupports.IdealField
