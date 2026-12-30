import RelaySelectedChosenIssuerNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- Transfer the existence of pairs only on the two specified domains. -/
private theorem selected_pair_in_target {X Y j D D' P s t : M.obj}
    (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (dx : M.mem D X) (dx' : M.mem D' X) (px : M.mem P X)
    (pairs : ∀ i k, M.mem i D → M.mem k D' → M.atPair P i k)
    (sd : M.mem s (M.app j D)) (td : M.mem t (M.app j D')) :
    M.mem (M.ordered s t) Y := by
  have adm : Adm M (fun Z q => ∀ i, M.mem i Z → M.mem i (q 0) →
      ∀ k, M.mem k Z → M.mem k (q 1) → graphIn M Z (q 2) i k) := by
    have a := graphIn_adm M 2 3 4 (by decide) (by decide) (by decide)
    refine (((Emb.member M 3 0).imp (((Emb.member M 4 1).imp a).all 4)).all 3).congr ?_
    intro Z q
    simp (disch := decide) only [Function.update_self,Function.update_of_ne]
  have moved := (el.transfer3 adm dx dx' px).mp (fun i ix id' k kx kd =>
    (graphIn_iff tx px ix kx).mpr (pairs i k id' kd))
  have sy := ty _ (el.1.2 _ dx).1 _ sd
  have yt := ty _ (el.1.2 _ dx').1 _ td
  have py := (el.1.2 _ px).1
  exact ty _ py _ ((graphIn_iff ty py sy yt).mp (moved _ sy sd _ yt td))

/-- Read the original binary extender table at the two issuing labels
by evaluating the two image functions on their respective domains. -/
theorem actual_selected_binary {δ W X Y j K A P I V E f g D D' s t : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (inc : M.sub (M.app W δ) X) (kx : M.mem K (M.app W δ)) (ax : M.mem A (M.app W δ))
    (prod : M.Product K K P) (target : M.Product I I V)
    (em : M.Map E (M.power P) (M.power V))
    (ee : ∀ R z, M.sub R P → (M.mem z (M.app E R) ↔ M.mem z V ∧ M.mem z (M.app j R)))
    (si : M.mem s I) (ti : M.mem t I)
    (ff : PartialFunctionOn M K A f D) (gg : PartialFunctionOn M K A g D')
    (sd : M.mem s (M.app j D)) (td : M.mem t (M.app j D')) (b : Bool) :
    ShortExtenderRead M E (M.ordered f s) (M.ordered g t) b ↔
      testAt M b (M.app (M.app j f) s) (M.app (M.app j g) t) := by
  obtain ⟨R,rp,rt⟩ := actual_short_binary_test prod ff gg b
  have px := limit_rank_product_object h v kx kx prod
  have rx := inc _ (rank_subset_mem v px rp)
  have dx := rank_subset_mem v kx ff.1
  have dx' := rank_subset_mem v kx gg.1
  have fx := inc _ (rank_map_mem h v dx ax ff.2.map)
  have gx := inc _ (rank_map_mem h v dx' ax gg.2.map)
  have source : BinaryTestIn M X f g R b := by
    intro z zx
    rw [rt z]
    constructor
    · rintro ⟨i,k,u,w,iu,kw,eq,test⟩
      obtain ⟨id',ua⟩ := pair_domain ff.2.map iu
      obtain ⟨kd,wa⟩ := pair_domain gg.2.map kw
      have ix := tx _ (inc _ dx) _ id'
      have kX := tx _ (inc _ dx') _ kd
      have ux := tx _ (inc _ ax) _ ua
      have wx := tx _ (inc _ ax) _ wa
      exact ⟨i,ix,k,kX,u,ux,w,wx,(graphIn_iff tx fx ix ux).mpr iu,
        (graphIn_iff tx gx kX wx).mpr kw,(ordered_in_iff tx zx ix kX).mpr eq,test⟩
    · rintro ⟨i,ix,k,kX,u,ux,w,wx,iu,kw,eq,test⟩
      exact ⟨i,k,u,w,(graphIn_iff tx fx ix ux).mp iu,(graphIn_iff tx gx kX wx).mp kw,
        (ordered_in_iff tx zx ix kX).mp eq,test⟩
  have moved : BinaryTestIn M Y (M.app j f) (M.app j g) (M.app j R) b :=
    (el.transfer3 (binary_test_in_adm M b) fx gx rx).mp source
  have sy := ty _ (el.1.2 _ (inc _ dx)).1 _ sd
  have yt := ty _ (el.1.2 _ (inc _ dx')).1 _ td
  have sty := selected_pair_in_target el tx ty (inc _ dx) (inc _ dx') (inc _ px)
    (fun i k id' kd => (prod _).mpr ⟨i,k,ff.1 _ id',gg.1 _ kd,rfl⟩) sd td
  have stv : M.mem (M.ordered s t) V := (target _).mpr ⟨s,t,si,ti,rfl⟩
  have fm := elementary_literal_map_image el tx ty (inc _ dx) (inc _ ax) fx ff.2.map
  have gm := elementary_literal_map_image el tx ty (inc _ dx') (inc _ ax) gx gg.2.map
  rw [short_extender_read_unique_test em ((M.laws.power_spec _ _).mpr rp) rt,
    ee _ _ rp,and_iff_right stv,moved _ sty]
  constructor
  · rintro ⟨i,iy,k,ky,u,uy,w,wy,iu,kw,ord,test⟩
    have eq := (ordered_in_iff ty sty iy ky).mp ord
    obtain ⟨is',kt⟩ := ordered_inj (M := M) eq
    rw [is',kt,map_at fm ((graphIn_iff ty (el.1.2 _ fx).1 iy uy).mp iu),
      map_at gm ((graphIn_iff ty (el.1.2 _ gx).1 ky wy).mp kw)]
    exact test
  · intro test
    have uy := ty _ (el.1.2 _ (inc _ ax)).1 _ (fm.2 _ sd).1
    have wy := ty _ (el.1.2 _ (inc _ ax)).1 _ (gm.2 _ td).1
    exact ⟨s,sy,t,yt,_,uy,_,wy,(graphIn_iff ty (el.1.2 _ fx).1 sy uy).mpr (fm.2 _ sd).2,
      (graphIn_iff ty (el.1.2 _ gx).1 yt wy).mpr (gm.2 _ td).2,
      (ordered_in_iff ty sty sy yt).mpr rfl,test⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
