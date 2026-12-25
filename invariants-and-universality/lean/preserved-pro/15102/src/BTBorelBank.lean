import BTDecoder
import BTComparable
import BTSheet
import BHD

/-! One measurable table for all continuum-sized guests with countable
blocks. Its inputs are real block labels and its values record all tuples
of natural-number slots. -/
namespace Blocks
open Cardinal InvariantsUniversality.KunenBorel IU.Root.Packing
variable {k : Type} [Field k] [Countable k] {lie : Bool}
  {T : Set (Term k × Term k)} {n : ℕ}

theorem realize_countable_sheet {G : Algebra k} (hm : Member lie T n ℵ₀ G.op)
    (hg : #G.V ≤ continuum) :
    ∃ P : Sheet k (ℕ → k) (Slot continuum) ℕ, P.Good lie T n ∧ Embeds G P.alg := by
  obtain ⟨Q,aq,mq,q,π,g,onto,hom,ann,nil,gen,del⟩ :=
    prepare_guest hm hg le_rfl aleph0_le_continuum
  obtain ⟨f,hf⟩ := into_d k hg
  obtain ⟨z,hz⟩ := into_d k ((mk_le_of_surjective onto).trans hg)
  obtain ⟨e⟩ := Cardinal.eq.mp (mk_nat.trans (mk_ord_toType ℵ₀).symm)
  let a : Slot continuum × ℕ → Slot continuum × Slot ℵ₀ := fun p => (p.1,e p.2)
  have gen' : Width.AlgGenerates G.op (g ∘ a) := by
    intro C h0 seed add smul mul
    refine gen C h0 ?_ add smul mul
    rintro ⟨b,l⟩
    obtain ⟨j,rfl⟩ := e.surjective l
    exact seed (b,j)
  have del' : Width.BlockDeletes q (π ∘ (g ∘ a)) Prod.fst := by
    intro b
    obtain ⟨d,hd,kill,keep⟩ := del b
    exact ⟨d,hd,fun p => kill (a p),fun p => keep (a p)⟩
  exact sheet_of_equiv hm.1 q π _ onto hom ann nil gen' del' (LinearEquiv.ofInjective f hf) z hz

theorem borel_sheet_bank [MeasurableSpace k] [MeasurableSingletonClass k] (hK : Kunen ℝ) :
    ∃ H : (Fin (n+1) → ℝ) → Sheet.Values n ℕ (ℕ → k), Measurable H ∧
      ∀ G : Algebra k, #G.V ≤ continuum → Member lie T n ℵ₀ G.op →
        ∃ i : Sheet.readers lie T n H, Embeds G i.val.alg := by
  obtain ⟨H,mH,cover⟩ := borel_common_cover (X := Sheet.Values n ℕ (ℕ → k)) n hK
  refine ⟨H,mH,?_⟩
  intro G hg hm
  obtain ⟨P,hp,emb⟩ := realize_countable_sheet hm hg
  obtain ⟨e,read⟩ := cover (Slot continuum) (mk_ord_toType _).le (P.encode n)
  obtain ⟨R,hr,alg,reg,entry⟩ := reindex_sheet P hp e
  refine ⟨⟨R,Sheet.reindex_reads P R e H hr reg entry read⟩,?_⟩
  change Embeds G R.alg
  rw [alg]
  exact emb

end Blocks
