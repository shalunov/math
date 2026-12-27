import IU8113Whole
open IU16410 IU823FO IU821FO IU8111 IU8113
universe u
set_option autoImplicit false
set_option relaxedAutoImplicit false

#check (IU8113.images_of_martin_all_events.{u} :
  ∀ M : Model.{u}, AD M → ∀ F, IU882.Maps M (IU882.Deg M) (IU882.Deg M) F →
    let p := ∀ A, M.sub A (IU882.Deg M) →
      ((∃ a : Real M, ∀ x, TLe a x → M.mem (read M F (degree x)) A) ↔
        Fair (fun x : Real M => M.mem (degree x) A))
    let q := ∀ c, M.mem c (IU882.Deg M) →
      Fair (fun x : Real M => M.mem x.v (M.sUnion (coneImage M F c)))
    let t := ∃ c : Real M, ∀ b, TLe c b → ∀ U : Real M,
      Enumerates b U → ComputableMass b U → (∃ k a, a < pow k ∧ Cap U k a) →
        ∃ x : Real M, M.mem x.v (read M F (degree b)) ∧ ¬OpenAt U 0 x
    let s := ∃ c : Real M, ∀ b, TLe c b →
      ∃ x : Real M, M.mem x.v (read M F (degree b)) ∧
        ∀ G, SchnorrTest b G → ∃ i, ¬OpenAt (entry M G i) 0 x
    (p ↔ q) ∧ (q ↔ t) ∧ (t ↔ s) ∧ (s ↔ p))
#check IU8113.images_of_martin_8_11_3
#check IU8113.graph_content_dichotomy
#check IU8113.images_of_martin_1_2_3
#check IU8113.random_above
#check IU8113.fair_iff_prefix
#print IU823FO.RawAD
#print IU823FO.AD
#print IU823FO.Computes
#print IU882.Maps
#print IU8113.CoinLaw
#print IU8113.PushLaw
#print IU8113.Fair
#print IU8111.Content
#print IU8111.Cap
#print IU8111.FloorAt
#print IU8111.Enumerates
#print IU8111.ComputableMass
#print IU8113.SchnorrTest
#print axioms IU8113.PositiveClosed
#print axioms IU8113.HitsAt
#print axioms IU8113.MovingHits
#print axioms IU8113.incidence_read
#print axioms IU8113.unit_content_iff
#print axioms IU8113.cut_iff_moving
#print axioms IU8113.graph_unit_cut
#print axioms IU8113.paid
#print axioms IU8113.paidD
#print axioms IU8113.paid_open
#print axioms IU8113.stamp
#print axioms IU8113.stampD
#print axioms IU8113.stamp_bit
#print axioms IU8113.stamp_injective
#print axioms IU8113.paid_bound
#print axioms IU8113.fair_to_prefix
#print axioms IU8113.prefix_union
#print axioms IU8113.positive_large
#print axioms IU8113.positive_not_fair
#print axioms IU8113.images_unit
#print axioms IU8113.images_to_moving
#print axioms IU8113.width
#print axioms IU8113.batchHit
#print axioms IU8113.place
#print axioms IU8113.widthD
#print axioms IU8113.batchHitD
#print axioms IU8113.places
#print axioms IU8113.tag
#print axioms IU8113.tagD
#print axioms IU8113.tag_lt
#print axioms IU8113.tag_inj
#print axioms IU8113.safe_payment
#print axioms IU8113.prefix_to_fair
#print axioms IU8113.fair_iff_prefix
#print axioms IU8113.large_positive
#print axioms IU8113.positive_iff
#print axioms IU8113.indicator
#print axioms IU8113.compact_positive
#print axioms IU8113.unit_iff_images
#print axioms IU8113.images_iff_moving
#print axioms IU8113.images_of_martin_1_2_3
#print axioms IU8113.shiftBy
#print axioms IU8113.shiftD
#print axioms IU8113.shiftBit
#print axioms IU8113.shift_degree
#print axioms IU8113.spliceAt
#print axioms IU8113.spliceD
#print axioms IU8113.spliceSpec
#print axioms IU8113.shift_agree
#print axioms IU8113.separated
#print axioms IU8113.SafePart
#print axioms IU8113.safeR
#print axioms IU8113.safeL
#print axioms IU8113.safeSize
#print axioms IU8113.decode_level
#print axioms IU8113.decode_slice
#print axioms IU8113.agree_of_eq
#print axioms IU8113.slice_level
#print axioms IU8113.tailPacking
#print axioms IU8113.positive_shift
#print axioms IU8113.degree_zero_one
#print axioms IU8113.SchnorrTest
#print axioms IU8113.SchnorrRandom
#print axioms IU8113.MovingSR
#print axioms IU8113.test_above
#print axioms IU8113.prefix_cap
#print axioms IU8113.test_for_null
#print axioms IU8113.schnorr_to_images
#print axioms IU8113.closed_extract
#print axioms IU8113.Outside
#print axioms IU8113.outsideD
#print axioms IU8113.empty_bound
#print axioms IU8113.trivial_outside
#print axioms IU8113.Tends
#print axioms IU8113.tendsD
#print axioms IU8113.le_stretch
#print axioms IU8113.stable_cost
#print axioms IU8113.Pull
#print axioms IU8113.pullD
#print axioms IU8113.Shield
#print axioms IU8113.shield_of_optimal
#print axioms IU8113.thinD
#print axioms IU8113.shieldD
#print axioms IU8113.Store
#print axioms IU8113.storeD
#print axioms IU8113.stores
#print axioms IU8113.Reject
#print axioms IU8113.rejects
#print axioms IU8113.PullTable
#print axioms IU8113.pull_table
#print axioms IU8113.Summable
#print axioms IU8113.Blend
#print axioms IU8113.Partial
#print axioms IU8113.blend_open
#print axioms IU8113.partials
#print axioms IU8113.blend_covers
#print axioms IU8113.partial_sub
#print axioms IU8113.partial_exact
#print axioms IU8113.blend_tail
#print axioms IU8113.blend_cap
#print axioms IU8113.blendApprox
#print axioms IU8113.Ticket
#print axioms IU8113.attempt
#print axioms IU8113.charge_eq
#print axioms IU8113.ticket_sound
#print axioms IU8113.ticket_exists
#print axioms IU8113.Lookup
#print axioms IU8113.lookup_in
#print axioms IU8113.lookup_eq
#print axioms IU8113.TestTicket
#print axioms IU8113.testTicketD
#print axioms IU8113.ticket_search
#print axioms IU8113.Snap
#print axioms IU8113.snap_in
#print axioms IU8113.snap_ce
#print axioms IU8113.aggregate
#print axioms IU8113.normalize
#print axioms IU8113.rounded_reaches
#print axioms IU8113.rounded_tail
#print axioms IU8113.Layers
#print axioms IU8113.layers_of_test
#print axioms IU8113.layerOf
#print axioms IU8113.gapBits
#print axioms IU8113.seekStage
#print axioms IU8113.firstStage
#print axioms IU8113.atStage
#print axioms IU8113.seek_pc
#print axioms IU8113.seek_reaches
#print axioms IU8113.timing
#print axioms IU8113.chunk
#print axioms IU8113.chunkPC
#print axioms IU8113.chunk_zero
#print axioms IU8113.chunk_succ
#print axioms IU8113.chunk_tail
#print axioms IU8113.legal_cap
#print axioms IU8113.chunks
#print axioms IU8113.half_positive
#print axioms IU8113.random_above
#print axioms IU8113.moving_to_schnorr
#print axioms IU8113.images_of_martin_8_11_3
#print axioms IU8113.images_of_martin_all_events
#print axioms IU8113.graph_content_dichotomy
