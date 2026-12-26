import IU311Infinite
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000


variable {I ar L J len O P K Q Z h n a b s t w : M.obj}

theorem block_at (mix : OnMixedCopy M I ar L J len O P K)
    (fam : Family M I ar L (Xh M)) (hc : Cell M I ar n a b) (bh : Bank M h) (hs : Xh M s) :
    Emits M L (twice M (rawBank M P) h) n a b s w ↔
      ∃ F, Small M F ∧ M.sub F s ∧ Block M I ar L (twice M (rawBank M P) h) n a b F w := by
  constructor
  · intro em
    obtain ⟨F,sm,sup,_⟩ := composed_support mix fam bh (emitted_occurs hc hs em)
    exact ⟨F,sm,emitted_bound hc hs em sup,sup,s,hs,em⟩
  · rintro ⟨_,_,sub,blk⟩
    exact block_replay mix fam hc bh blk hs sub

theorem shared_block {m d c : M.obj} (mix : OnMixedCopy M I ar L J len O P K)
    (fam : Family M I ar L (Xh M)) (hc : Cell M I ar n a b) (hd : Cell M I ar m d c)
    (bh : Bank M h) (hs : Xh M s) (ht : Xh M t)
    (es : Emits M L (twice M (rawBank M P) h) n a b s w)
    (et : Emits M L (twice M (rawBank M P) h) m d c t w) :
    ∃ F, M.sub F s ∧ M.sub F t ∧ Block M I ar L (twice M (rawBank M P) h) n a b F w ∧
      Block M I ar L (twice M (rawBank M P) h) m d c F w := by
  obtain ⟨F,_,fs,bl⟩ := (block_at mix fam hc bh hs).mp es
  obtain ⟨G,_,gt,br⟩ := (block_at mix fam hd bh ht).mp et
  obtain rfl := support_unique bl.1 br.1
  exact ⟨F,fs,gt,bl,br⟩

theorem cell_laws (ad : AD M) (mix : OnMixedCopy M I ar L J len O P K)
    (fam : Family M I ar L (Xh M)) (raw : Raw M Q Z)
    (bank : UniformCells M I ar L (build M (rawBank M P)) Q) :
    Sections M I ar L (twice M (rawBank M P) (rawBank M Q)) := by
  intro n a b hc
  have bh := (rawSupply raw).1
  refine ⟨fun _ hs _ => block_at mix fam hc bh hs,
    fun _ _ _ bl br => support_unique bl.1 br.1,
    fun hv _ sm sub => blocks_infinite ad mix fam raw bank hc hv ⟨sm,sub⟩,?_,?_⟩
  · intro c hd hne s t w hs ht es et
    obtain ⟨_,fs,_,_,br⟩ := shared_block mix fam hc hd bh hs ht es et
    have right := block_replay mix fam hd bh br hs fs
    apply hne
    apply M.ext
    intro i
    by_cases hi : M.mem i n
    · exact (es i hi).trans (right i hi).symm
    · exact ⟨fun h => (hi (hc.2.1 i h)).elim,fun h => (hi (hd.2.1 i h)).elim⟩
  · intro m d c hd s t U hs ht eq w
    have hu : Xh M U := xh_cut hs (fun i hi => ((eq i).mp hi).1)
    constructor
    · rintro ⟨es,et⟩
      obtain ⟨F,fs,ft,bl,br⟩ := shared_block mix fam hc hd bh hs ht es et
      have fu : M.sub F U := fun i hi => (eq i).mpr ⟨fs _ hi,ft _ hi⟩
      exact ⟨block_replay mix fam hc bh bl hu fu,block_replay mix fam hd bh br hu fu⟩
    · rintro ⟨el,er⟩
      obtain ⟨F,fu,_,bl,br⟩ := shared_block mix fam hc hd bh hu hu el er
      exact ⟨block_replay mix fam hc bh bl hs (fun i hi => ((eq i).mp (fu i hi)).1),
        block_replay mix fam hd bh br ht (fun i hi => ((eq i).mp (fu i hi)).2)⟩

end IU311Internal
