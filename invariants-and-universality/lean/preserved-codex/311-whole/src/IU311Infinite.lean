import IU311Replicate
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000


variable {I ar L J len O P K Q Z g h n a b A F s t w : M.obj}

theorem row_payload (bg : Bank M g) (hf : Win M F)
    {k : N M} (code : CodeRow M g F k A) : Payload M g A = F := by
  apply M.ext
  intro r
  rw [payload_iff]
  constructor
  · rintro ⟨_,z,hz,h⟩
    obtain ⟨j,rfl⟩ := code.2 _ hz
    rwa [data_point bg hf] at h
  · intro hr
    obtain ⟨z,hz⟩ := has_point code.1
    obtain ⟨j,rfl⟩ := code.2 _ hz
    exact ⟨hf.2 _ hr,_,hz,by rwa [data_point bg hf]⟩

theorem row_at_input (bg : Bank M g) (hf : Win M F)
    {k : N M} (code : CodeRow M g F k A) :
    M.sub A (read M (build M g) F) := by
  intro z hz
  obtain ⟨j,rfl⟩ := code.2 _ hz
  rw [(build_spec _).2 _ (win_xh hf),carries bg hf]
  exact fun _ e => e

theorem slice_block (mix : OnMixedCopy M I ar L J len O P K) (fam : Family M I ar L (Xh M))
    (hc : Cell M I ar n a b) (bh : Bank M h) (hf : Win M F)
    {i : M.obj} (slice : SliceLabel M I ar L (build M (rawBank M P)) n a b h F i w) :
    Block M I ar L (twice M (rawBank M P) h) n a b F w := by
  obtain ⟨A,⟨sup,s,hs,em⟩,code⟩ := slice
  obtain ⟨B,_,sup',loc⟩ := actual_support_and_local mix fam (emitted_occurs hc hs em)
  obtain rfl := support_unique sup sup'
  have x := win_xh hf
  have emit : Emits M L (twice M (rawBank M P) h) n a b F w :=
    (emits_twice x).mpr (replay_cell hc hs (build_X bh x).1 em sup loc (row_at_input bh hf code))
  have hsup := twice_support fam bh (emitted_occurs hc x emit) sup loc
  rw [row_payload bh hf code] at hsup
  exact ⟨hsup,F,x,emit⟩

theorem varies_first (mix : OnMixedCopy M I ar L J len O P K)
    (fam : Family M I ar L (Xh M)) (hc : Cell M I ar n a b) (raw : Raw M Q Z)
    (varies : Varies M L (twice M (rawBank M P) (rawBank M Q)) n a b) :
    ∃ A w, Win M A ∧ A ≠ M.empty ∧ (∀ z, M.mem z A → InPool M Q z) ∧
      Block M I ar L (build M (rawBank M P)) n a b A w := by
  obtain ⟨s,t,w,hs,ht,yes,no⟩ := varies
  have bh := (rawSupply raw).1
  have hit := (emits_twice hs).mp yes
  have xs := (build_X bh hs).1
  have occ := emitted_occurs hc xs hit
  obtain ⟨A,sm,sup,loc⟩ := actual_support_and_local mix fam occ
  refine ⟨A,w,first_win occ sm sup,?_,?_,sup,_,xs,hit⟩
  · intro eq
    apply no
    apply (emits_twice ht).mpr
    exact replay_cell hc xs (build_X bh ht).1 hit sup loc (by rw [eq]; exact empty_sub _)
  · intro z hz
    have h := emitted_bound hc xs hit sup z hz
    rw [(build_spec _).2 _ hs,batch_spec bh] at h
    obtain ⟨D,hD,_,k,j,rfl⟩ := h
    exact point_pool _ hD

theorem block_countable {e l : M.obj} (fam : Family M I ar L (Xh M))
    (cp : Copy M e l) (hc : Cell M I ar n a b) (hf : Win M F)
    (atF : ∀ w, Block M I ar L e n a b F w → Emits M L e n a b F w) :
    ∃ B, Xh M B ∧ ∀ w, M.mem w B ↔ Block M I ar L e n a b F w := by
  obtain ⟨i,hi,yes⟩ := mask_pos hc
  obtain ⟨hj,eq⟩ := hc.1.2.2 i hi
  have ha := (fam.2.2.2 _ hj).2.2
  rw [eq] at ha
  have h := ha _ (one_input (cp.2.2.1 _ (win_xh hf)))
  obtain ⟨B,hb⟩ := sep (p:=Block M I ar L e n a b F) (by apply cellBlockD <;> obj311)
    (a:=read M (read M L (read M a i)) (unary M (read M e F)))
  exact ⟨B,xh_cut h (fun _ he => ((hb _).mp he).1),fun w =>
    (hb w).trans ⟨And.right,fun hw => ⟨(atF _ hw _ hi).mp yes,hw⟩⟩⟩

theorem block_replay (mix : OnMixedCopy M I ar L J len O P K) (fam : Family M I ar L (Xh M))
    (hc : Cell M I ar n a b) (bh : Bank M h)
    (blk : Block M I ar L (twice M (rawBank M P) h) n a b F w) (ht : Xh M t) (sub : M.sub F t) :
    Emits M L (twice M (rawBank M P) h) n a b t w := by
  obtain ⟨sup,s,hs,em⟩ := blk
  obtain ⟨_,_,sup',loc⟩ := composed_support mix fam bh (emitted_occurs hc hs em)
  obtain rfl := support_unique sup sup'
  exact replay_cell hc hs ht em sup loc sub

theorem blocks_infinite (ad : AD M) (mix : OnMixedCopy M I ar L J len O P K)
    (fam : Family M I ar L (Xh M)) (raw : Raw M Q Z)
    (bank : UniformCells M I ar L (build M (rawBank M P)) Q)
    (hc : Cell M I ar n a b)
    (varies : Varies M L (twice M (rawBank M P) (rawBank M Q)) n a b)
    (hf : Win M F) :
    ∃ B, X M B ∧ ∀ w, M.mem w B ↔
      Block M I ar L (twice M (rawBank M P) (rawBank M Q)) n a b F w := by
  obtain ⟨bg,cg⟩ := rawSupply mix.1
  obtain ⟨bh,ch⟩ := rawSupply raw
  obtain ⟨B,hB,eb⟩ := block_countable fam (twice_copy bg cg bh ch) hc hf
    (fun _ blk => block_replay mix fam hc bh blk (win_xh hf) (fun _ h => h))
  refine ⟨B,?_,eb⟩
  let R := SliceLabel M I ar L (build M (rawBank M P)) n a b (rawBank M Q) F
  apply disjoint_slices hB R (slice_def _ _ _ _ _ _ _ _ _) _
    (fun _ _ _ hi hj => slices_separate bh hf hi hj)
  obtain ⟨A,w,hA,ne,inside,act⟩ := varies_first mix fam hc raw varies
  let l : N M := ⟨n,hc.1.1⟩
  have ha : OrdSeq M I l a := ⟨hc.1.2.1,fun i hi => (hc.1.2.2 i hi).1⟩
  intro k
  obtain ⟨v,hv⟩ := make_slice ad raw bank ha hc.2.1 hA ne inside act hf k
  exact ⟨v,(eb _).mpr (slice_block mix fam hc bh hf hv),hv⟩

end IU311Internal
