import RelaySelectedShortCarrierNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

/-- In the literal short carrier the predecessor moves a partial
function and the issuer moves its support. The two image tables test
precisely the represented points in the original transitive successor. -/
theorem actual_selected_mixed_short_carrier {δ W η W' p X Y a κ A I D S Q B T f j K R V E₁ E₂ H P q : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (h' : Inaccessible M η) (v' : levels M η W')
    (pre : Elementary M (M.app W δ) (M.app W' η) p)
    (issuer : Elementary M X Y a) (tx : M.isTrans X) (ty : M.isTrans Y)
    (inc : M.sub (M.app W δ) X) (ax : M.mem A (M.app W δ))
    (c : SelectedShortCarrier M (M.app W δ) κ A I D S Q B T f j K R V E₁ E₂ H P q)
    (agree : ∀ Z, M.sub Z K → M.app p Z = M.app a Z)
    (pairs : ∀ Z, M.sub Z R → M.app p Z = M.app a Z) :
    ∃ H' P',
      (∀ g, M.mem g H' ↔ ∃ C, PartialFunctionOn M (M.app p K) (M.app p A) g C) ∧
      (∀ w, M.mem w P' ↔ ShortRepresentative M (M.app p K) (M.app p A)
        H' (M.app a E₁) (M.app a I) w) ∧
      (∀ g s, M.mem (M.ordered g s) P → M.mem (M.ordered (M.app p g) (M.app a s)) P') ∧
      ∀ g s l t, M.mem (M.ordered g s) P → M.mem (M.ordered l t) P → ∀ b,
        ShortExtenderRead M (M.app a E₂) (M.ordered (M.app p g) (M.app a s))
          (M.ordered (M.app p l) (M.app a t)) b ↔
        testAt M b (M.app q (M.ordered g s)) (M.app q (M.ordered l t)) := by
  have tw := v.trans h.1.1 (at_top _ _)
  have tr := v'.trans h'.1.1 (at_top _ _)
  have wc i k (ix : M.mem i (M.app W δ)) (kx : M.mem k (M.app W δ)) :=
    rank_limit_closed_ordered v h.1.1 (inaccessible_no_last_rank h) ix kx
  have tc i k (ix : M.mem i (M.app W' η)) (kx : M.mem k (M.app W' η)) :=
    rank_limit_closed_ordered v' h'.1.1 (inaccessible_no_last_rank h') ix kx
  have unpack g s (gs : M.mem (M.ordered g s) P) :
      ∃ C Z, M.mem g (M.app W δ) ∧ M.mem s I ∧ PartialFunctionOn M K A g C ∧
        M.atPair E₁ C Z ∧ M.mem s Z := by
    obtain ⟨g',s',C,Z,_,si,gg,cz,sz,eq⟩ := (c.reps _).mp gs
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    exact ⟨C,Z,rank_map_mem h v (rank_subset_mem v c.domain gg.1) ax gg.2.map,si,gg,cz,sz⟩
  obtain ⟨H',P',part,reps⟩ := actual_short_representatives (V := M)
    (κ := M.app p K) (A := M.app p A) (E₁ := M.app a E₁) (Λ := M.app a I)
  refine ⟨H',P',part,reps,?_,?_⟩
  · intro g s gs
    obtain ⟨C,Z,gx,si,gg,cz,sz⟩ := unpack _ _ gs
    have sx := inc _ (tw _ c.labels _ si)
    have cx := rank_subset_mem v c.domain gg.1
    have zx := Emb.edge_mem tx (inc _ c.unary) cz
    have pc := (pre.1.2 _ cx).1
    have sub : M.sub (M.app p C) (M.app p K) := by
      have law := ((Emb.member M 3 0).imp (Emb.member M 3 1)).all 3
      have img := (pre.transfer3 law cx c.domain cx).mp (fun x _ xc => gg.1 _ xc)
      exact fun x xc => img _ (tr _ pc _ xc) xc
    have ff : PartialFunctionOn M (M.app p K) (M.app p A) (M.app p g) (M.app p C) :=
      ⟨sub,LevyGraph.of_map (elementary_literal_map_image pre tw tr cx ax gx gg.2.map)⟩
    have moved := elementary_atPair_image issuer tx ty (inc _ c.unary) (inc _ cx) zx cz
    rw [← agree _ gg.1] at moved
    exact (reps _).mpr ⟨_,_,_,_,(part _).mpr ⟨_,ff⟩,(issuer.mem_iff sx (inc _ c.labels)).mpr si,
      ff,moved,(issuer.mem_iff sx zx).mpr sz,rfl⟩
  · intro g s l t gs lt b
    obtain ⟨C,_,gx,si,gg,_,_⟩ := unpack _ _ gs
    obtain ⟨C',_,lx,ti,ll,_,_⟩ := unpack _ _ lt
    have sx := tw _ c.labels _ si
    have tX := tw _ c.labels _ ti
    have rx := rank_power_mem h v (limit_rank_product_object h v c.domain c.domain c.sourcePairs)
    have vx := rank_power_mem h v (limit_rank_product_object h v c.labels c.labels c.targetPairs)
    have equiv := short_extender_copy_two_seed_tests (t := b) pre issuer tw tr tx ty
      wc tc gx lx gg ll c.sourcePairs c.table₂ (inc _ c.binary) (inc _ rx) (inc _ vx)
      rx pairs (inc _ sx) (inc _ tX) (inc _ (wc _ _ sx tX))
    exact equiv.symm.trans (c.atomic _ _ gs lt b)

end IU13B2.Dyadic.InternalTree.Loom.RankSets
