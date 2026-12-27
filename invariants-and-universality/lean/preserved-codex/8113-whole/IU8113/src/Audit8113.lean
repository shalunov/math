import IU8113Images
open IU16410 IU823FO IU882 IU8113

universe u
set_option autoImplicit false
set_option relaxedAutoImplicit false

#check (IU8113.images_of_martin_1_2.{u} :
  ∀ M : Model.{u}, RawAD M → ∀ F, Maps M (Deg M) (Deg M) F →
    ∃ U V L, Ultra M (Deg M) U ∧ Martin M U ∧ Ultra M (Deg M) V ∧
      (∀ A, M.sub A (Deg M) → (M.mem A V ↔ M.mem (inv M (Deg M) F A) U)) ∧
      (∀ A, M.mem A L ↔ M.sub A (Deg M) ∧ Fair (fun r : Real M => M.mem (degree r) A)) ∧
      (∀ a : Real M, TLe a (blank M) → ∀ A, M.sub A (Deg M) →
        (M.mem A L ↔ Fair (fun r : Real M => M.mem (degree (join a r)) A))) ∧
      (V = L ↔ ∀ c, M.mem c (Deg M) →
        Fair (fun r : Real M => M.mem r.v (M.sUnion (coneImage M F c)))) ∧
      (V = L → ∀ a : Real M, ∃ b : Real M, TLe a b ∧ ∀ x, TLe b x →
        ∀ z : Real M, TLe z a → (¬ Fair (fun r : Real M => ¬ Avoids z r)) →
          ∃ r : Real M, M.mem r.v (read M F (degree x)) ∧ Avoids z r))

#check (IU8113.push_iff_images.{u} :
  ∀ {M : Model.{u}} {F : M.obj}, AD M → Maps M (Deg M) (Deg M) F →
    ((∀ A, M.sub A (Deg M) →
      ((∃ b : Real M, ∀ x, TLe b x → M.mem (read M F (degree x)) A) ↔
        Fair (fun r : Real M => M.mem (degree r) A))) ↔
     (∀ c, M.mem c (Deg M) → Fair (fun r : Real M => M.mem r.v (M.sUnion (coneImage M F c))))))

#check IU8113.image_spec
#check IU8113.image_real
#check IU8113.union_iff
#check IU8113.internal_laws
#check IU8113.images_iff_hits
#check IU8113.push_iff_bank
#check IU8113.push_iff_oracle
#check IU8113.fixed_oracle_closed
#print IU8113.Fair
#print IU222FO.Budget
#print IU8113.Avoids
#print IU8113.OracleHits
#print IU8113.BankHits
#print IU8113.FixedHits
#print IU8113.Pos
#print IU8113.Meets
#print IU8113.Above
#print IU8113.coneImage
#print IU882.Maps
#print IU882.Martin
#print IU823FO.AD
#print IU823FO.RawAD

#print axioms IU8113.Fair
#print axioms IU8113.fair_iff
#print axioms IU8113.Fair.mono
#print axioms IU8113.Fair.inter
#print axioms IU8113.Fair.point
#print axioms IU8113.blank_le
#print axioms IU8113.prefix_eq
#print axioms IU8113.CoinLaw
#print axioms IU8113.coin_law
#print axioms IU8113.coin_prefix
#print axioms IU8113.Above
#print axioms IU8113.above_iff
#print axioms IU8113.coneImage
#print axioms IU8113.image_spec
#print axioms IU8113.image_sub
#print axioms IU8113.on_cone
#print axioms IU8113.image_real
#print axioms IU8113.member_degree
#print axioms IU8113.union_iff
#print axioms IU8113.PushCoin
#print axioms IU8113.FullImages
#print axioms IU8113.decision
#print axioms IU8113.push_to_images
#print axioms IU8113.full_on_base
#print axioms IU8113.images_to_push
#print axioms IU8113.push_iff_images
#print axioms IU8113.PushLaw
#print axioms IU8113.push_eval
#print axioms IU8113.eq_iff_push
#print axioms IU8113.internal_laws
#print axioms IU8113.Pos
#print axioms IU8113.Meets
#print axioms IU8113.FixedHits
#print axioms IU8113.images_to_hits
#print axioms IU8113.hits_to_images
#print axioms IU8113.images_iff_hits
#print axioms IU8113.joined_bases
#print axioms IU8113.BankHits
#print axioms IU8113.hits_to_bank
#print axioms IU8113.bank_to_hits
#print axioms IU8113.push_iff_bank
#print axioms IU8113.OracleHits
#print axioms IU8113.bank_to_oracle
#print axioms IU8113.oracle_to_hits
#print axioms IU8113.push_iff_oracle
#print axioms IU8113.Avoids
#print axioms IU8113.closedSet
#print axioms IU8113.dAvoids
#print axioms IU8113.closed_spec
#print axioms IU8113.closed_graph
#print axioms IU8113.fixed_oracle_closed
#print axioms IU8113.images_of_martin_1_2
