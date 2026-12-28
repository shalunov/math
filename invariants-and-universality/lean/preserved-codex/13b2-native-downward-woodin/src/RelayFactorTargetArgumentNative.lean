import RelayPackedWitnessNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

theorem elementary_atPair_image
    {X Y j P x y : V.obj} (e : Elementary V X Y j)
    (tx : V.isTrans X) (ty : V.isTrans Y) (pX : V.mem P X) (xX : V.mem x X) (yX : V.mem y X)
    (xy : V.atPair P x y) : V.atPair (V.app j P) (V.app j x) (V.app j y) := by
  have h := (e.transfer3 (graphIn_adm V 0 1 2 (by decide) (by decide) (by decide)) pX xX yX).mp
    ((graphIn_iff tx pX xX yX).mpr xy)
  exact (graphIn_iff ty (e.1.2 _ pX).1 (e.1.2 _ xX).1 (e.1.2 _ yX).1).mp h

/-- Once the coordinate names have been canonically resampled to one
common seed, the exact original target argument tuple itself is the
value of one internally coded tuple-valued source name. -/
theorem one_name_for_actual_target_arguments
    {X Y j n D A H S U F z s : V.obj}
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (nx : V.mem n X) (ax : V.mem A X) (dx : V.mem D X) (hx : V.mem H X)
    (fx : V.mem F X) (same : V.app j n = n)
    (fix : ∀ i, V.mem i n → V.app j i = i)
    (smap : V.Map s n U) (inside : V.sub U (V.app j A))
    (fm : V.Map F n S)
    (all : ∀ i, V.mem i n → V.mem (V.app F i) X ∧
      V.Map (V.app F i) D A ∧ V.atPair (V.app j (V.app F i)) z (V.app s i))
    (stock : ∀ t, V.mem t H ↔ V.Map t n A)
    (bounded : ∀ P, V.Map P D H → V.mem P X)
    (seed : V.mem z (V.app j D)) :
    ∃ P, V.Map P D H ∧ V.mem P X ∧ V.mem s Y ∧ V.atPair (V.app j P) z s := by
  obtain ⟨P,pm,pr⟩ := pack_original_name_family fm (fun i hi => (all _ hi).2.1) stock
  have px := bounded _ pm
  obtain ⟨t,th,zt,_⟩ := seed_image_apply e tx ty dx px hx pm seed
  have tY := ty _ (e.1.2 _ hx).1 _ th
  have tt := (elementary_full_function_space e tx ty nx ax hx stock _ tY).mp th
  rw [same] at tt
  have sm : V.Map s n (V.app j A) := ⟨smap.1,fun i hi => ⟨inside _ (smap.2 _ hi).1,(smap.2 _ hi).2⟩⟩
  have zY := ty _ (e.1.2 _ dx).1 _ seed
  have ts : t = s := model_word_eq_of_eval tt sm (by
    intro i hi
    have ix := tx _ nx _ hi
    obtain ⟨fx',_,fz⟩ := all _ hi
    have atJ := elementary_atPair_image e tx ty fx ix fx' (fm.2 _ hi).2
    have iY := (e.1.2 _ ix).1
    rw [fix _ hi] at atJ iY
    have vY := ty _ (e.1.2 _ ax).1 _ (sm.2 _ hi).1
    have r := elementary_pack_original_reads e tx ty px fx pm pr zY tY iY
      (e.1.2 _ fx').1 vY zt atJ fz
    exact map_at tt r)
  exact ⟨P,pm,px,ts ▸ tY,ts ▸ zt⟩

end IU13B2.Dyadic.InternalTree.Loom
