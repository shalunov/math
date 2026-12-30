import RelaySelectedShortSquaresNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- Changing one coordinate is possible on every tuple in the image
stock. The relation recording the possible inputs is the full product. -/
private theorem aligned_tuple_replace {X Y j A n C R i : M.obj}
    (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (nx : M.mem n X) (ax : M.mem A X) (cx : M.mem C X) (rx : M.mem R X)
    (fn : M.app j n = n) (fi : M.app j i = i) (ni : M.mem i n)
    (cc : codes M n A C) (prod : M.Product C A R) :
    ∀ s a, M.mem s (M.app j C) → M.mem a (M.app j A) →
      ReplaceRead M n (M.app j C) i s a := by
  have rel : M.Rel C A R (ReplaceRead M n C i) := by
    refine ⟨fun z zr => (prod z).mp zr,?_⟩
    intro s a sc aa
    constructor
    · intro _
      have sm := (cc _).mp sc
      obtain ⟨t,tm,rest,hit⟩ := Emb.change_at (a := i) sm aa
      refine ⟨t,(cc _).mpr tm,(hit ni) ▸ (tm.2 _ ni).2,?_⟩
      intro k x y kn ki sx ty'
      rw [← map_at sm sx,← map_at tm ty']
      exact rest k kn ki
    · exact fun _ => (prod _).mpr ⟨s,a,sc,aa,rfl⟩
  intro s a sc aa
  exact (elementary_replace_relation el tx ty cx ax rx nx cx (tx _ nx _ ni)
    fn fi rel _ _ sc aa).mp (elementary_product_seed el tx ty cx ax rx prod sc aa)

private def AlignedTuplePrefix (M : ZFCModel.{0}) (k t u : M.obj) :=
  ∀ i x y, M.mem i k → M.atPair t i x → M.atPair u i y → x = y

/-- A nonempty internal stock of n-tuples closed under replacements
contains every n-tuple, even at a nonstandard internal arity. -/
private theorem aligned_tuple_fill {n A C : M.obj}
    (nw : M.mem n M.omega) (start : ∃ s, M.mem s C)
    (inside : ∀ s, M.mem s C → M.Map s n A)
    (step : ∀ i, M.mem i n → ∀ s a, M.mem s C → M.mem a A → ReplaceRead M n C i s a) :
    codes M n A C := by
  intro t
  refine ⟨inside _,?_⟩
  intro tm
  have build : ∀ k, M.mem k M.omega → M.sub k n → ∃ u, M.mem u C ∧
      AlignedTuplePrefix M k t u := by
    refine M.induct (push n (push C (M.env t)))
      (fun q => M.sub (q 0) (q 1) →
        ∃ u, M.mem u (q 2) ∧ AlignedTuplePrefix M (q 0) (q 3) u)
      (by unfold AlignedTuplePrefix; sets16410) ?_ ?_
    · intro _
      obtain ⟨s,sc⟩ := start
      exact ⟨s,sc,fun i _ _ hi => (M.laws.empty_spec i hi).elim⟩
    · intro k _ ih sub
      change M.sub (M.succ k) n at sub
      change M.sub k n → ∃ u, M.mem u C ∧ AlignedTuplePrefix M k t u at ih
      obtain ⟨u,uc,agree⟩ := ih (fun _ hi => sub _ ((M.mem_succ _ _).mpr (.inl hi)))
      have kn := sub _ ((M.mem_succ _ _).mpr (.inr rfl))
      obtain ⟨w,wc,hit,rest⟩ := step _ kn _ _ uc (tm.2 _ kn).1
      refine ⟨w,wc,?_⟩
      change AlignedTuplePrefix M (M.succ k) t w
      intro i x y ik ix iy
      have inn := sub _ ik
      rcases (M.mem_succ _ _).mp ik with lt|rfl
      · have ne : i ≠ k := fun e => IU16410.not_self M k (e ▸ lt)
        have iu := ((inside _ uc).2 _ inn).2
        exact (agree _ _ _ lt ix iu).trans (rest _ _ _ inn ne iu iy)
      · have wm := inside _ wc
        exact (map_at tm ix).symm.trans ((map_at wm hit).symm.trans (map_at wm iy))
  obtain ⟨u,uc,agree⟩ := build _ nw (fun _ hi => hi)
  have um := inside _ uc
  have eq := M.map_ext tm um (fun _ ii => agree _ _ _ ii (tm.2 _ ii).2 (um.2 _ ii).2)
  exact eq.symm ▸ uc

/-- Every ambient tuple on the image set belongs to the image of the
original stock. Only transitivity is needed of the target Y. -/
theorem actual_aligned_tuple_stock {δ W X Y j A n C : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (inc : M.sub (M.app W δ) X) (ax : M.mem A (M.app W δ))
    (a0 : ∃ a, M.mem a A) (nw : M.mem n M.omega) (cc : codes M n A C) :
    codes M n (M.app j A) (M.app j C) := by
  have tr := v.trans h.1.1 (at_top _ _)
  have wx := rank_omega_mem h v
  have nx := tr _ wx _ nw
  have fix := (actual_selected_omega_fixed el tx ty (inc _ wx)).2
  obtain ⟨P,pp⟩ := M.cartesian n A
  have cx := rank_subset_mem v (rank_power_mem h v (limit_rank_product_object h v nx ax pp))
    (show M.sub C (M.power P) from fun f fc => (M.laws.power_spec _ _).mpr
      (fun z zf => (pp _).mpr ((LevyGraph.of_map ((cc _).mp fc)).1 _ zf)))
  obtain ⟨R,rp⟩ := M.cartesian C A
  have rx := limit_rank_product_object h v cx ax rp
  refine aligned_tuple_fill nw ?_ ?_ ?_
  · obtain ⟨a,aa⟩ := a0
    obtain ⟨s,sm,_⟩ := Emb.constant n aa
    have sc := (cc _).mpr sm
    exact ⟨_,(el.mem_iff (inc _ (tr _ cx _ sc)) (inc _ cx)).mpr sc⟩
  · intro s sc
    have sy := ty _ (el.1.2 _ (inc _ cx)).1 _ sc
    have m := (elementary_full_function_space el tx ty (inc _ nx) (inc _ ax)
      (inc _ cx) cc _ sy).mp sc
    rwa [fix _ nw] at m
  · intro i ni
    exact aligned_tuple_replace el tx ty (inc _ nx) (inc _ ax) (inc _ cx) (inc _ rx)
      (fix _ nw) (fix _ (M.omega_ord.1 _ nw _ ni)) ni cc rp

end IU13B2.Dyadic.InternalTree.Loom.RankSets
