import IU884Slots

namespace InvariantsUniversality.Internal884.Bind
open ZF IU823FO IU821FO Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxHeartbeats 2500000

theorem region_set {P : Bitstream M → Prop} (d : Region (model M) P) :
    ∃ U : M, Sub U (power ωₘ) ∧ ∀ a : Bitstream M, a.v ∈ₘ U ↔ P a := by
  obtain ⟨U,e⟩ := IU823FO.sep (M:=model M) (power ωₘ) (d (RV.view (V.root _)))
  refine ⟨U,fun _ h => ((e _).mp h).1,fun a => (e a.v).trans ?_⟩
  rw [view_eq]
  exact and_iff_right (power_spec.mpr a.sub)

theorem misses (B : Bitstream M) (j n : Index M) (L : M) :
    ∃ R : M, Sub R (prod ωₘ (power ωₘ)) ∧ ∀ i : Index M, ∀ a : Bitstream M,
      edge R i.v a.v ↔ Cyl n.v L a.v ∧ ¬ stage B j i a := by
  obtain ⟨S,s⟩ := IU823FO.sep (M:=model M) (prod ωₘ (power ωₘ))
    (p:=fun z => ∃ i : Index M, ∃ a : Bitstream M,
      z = (model M).ordered i.v a.v ∧ ¬ stage B j i a)
    (by repeat' first | with_reducible apply stageD | jl1)
  obtain ⟨R,r⟩ := separation S (fun z => ∃ i a, IsOP i a z ∧ Cyl n.v L a) (by iu884_formula)
  refine ⟨R,fun z hz => ((s _).mp ((r _).mp hz).1).1,fun i a => edge_iff.trans ((r _).trans ?_)⟩
  constructor
  · rintro ⟨h,_,_,t,k⟩
    obtain ⟨_,rfl⟩ := op_inj (op_spec.mp t)
    obtain ⟨_,m,b,e,q⟩ := (s _).mp h
    obtain ⟨v,w⟩ := op_inj e
    obtain rfl := N.ext v
    obtain rfl := IU823FO.Real.ext w
    exact ⟨k,q⟩
  · rintro ⟨k,q⟩
    exact ⟨(s _).mpr ⟨op_mem.mpr ⟨i.ok,power_spec.mpr a.sub⟩,i,a,rfl,q⟩,
      _,_,op_spec.mpr rfl,k⟩

theorem sub_le {i j : Index M} (h : Sub i.v j.v) : i ≤ j :=
  (total i j).resolve_right fun e => mem_irrefl _ (h _ e)

theorem le_sub {i j : Index M} (h : i ≤ j) : Sub i.v j.v := fun x hx =>
  tll (a:=⟨x,nat_sub _ i.ok _ hx⟩) hx h

theorem uniform_stage (B : Bitstream M) (j n : Index M) (L : M)
    (c : ∀ a : Bitstream M, Cyl n.v L a.v → OpenAt B j a) :
    ∃ m : Index M, n ≤ m ∧ ∀ a : Bitstream M, Cyl n.v L a.v → stage B j m a := by
  obtain ⟨R,sub,h⟩ := misses B j n L
  have down : Decreases R := by
    intro i k x hi hk d g
    let y : Bitstream M := ⟨x,power_spec.mp (op_mem.mp (sub _ (edge_iff.mp g))).2⟩
    obtain ⟨u,t⟩ := (h ⟨k,hk⟩ y).mp g
    exact (h ⟨i,hi⟩ y).mpr ⟨u,fun w => t (stage_mono (sub_le (i:=⟨i,hi⟩) (j:=⟨k,hk⟩) d) _ w)⟩
  have closed : ∀ i, i ∈ₘ ωₘ → PrefixClosed (edge R i) := by
    intro i hi x hx f
    let k : Index M := ⟨i,hi⟩
    let a : Bitstream M := ⟨x,hx⟩
    by_cases u : Cyl n.v L x
    · have t : stage B j k a := by
        by_contra v
        exact f ((h k a).mpr ⟨u,v⟩)
      refine ⟨_,hi,fun y hy p g => ?_⟩
      exact ((h k ⟨y,hy⟩).mp g).2 (stageL B j k a _ (agree_bits.mpr p) t)
    obtain ⟨d,hd,e⟩ := cylinder_closed (nat_sub _ n.ok) (ordinal_finite n.ok) x hx u
    exact ⟨_,hd,fun y hy p g => e y hy p ((h k ⟨y,hy⟩).mp g).1⟩
  by_contra fail
  have ne : ∀ i, i ∈ₘ ωₘ → ∃ x, Tape x ∧ edge R i x := by
    intro i hi
    let k : Index M := ⟨i,hi⟩
    by_contra empty
    apply fail
    refine ⟨plus n k,leP _ _,fun a u => stage_mono (leQ _ _) a ?_⟩
    by_contra t
    exact empty ⟨_,a.sub,(h k a).mpr ⟨u,t⟩⟩
  obtain ⟨x,hx,t⟩ := nested_intersection R down ne closed
  let a : Bitstream M := ⟨x,hx⟩
  have q (i : Index M) := (h i a).mp (t _ i.ok)
  obtain ⟨i,hi⟩ := (covered B a j).mp (c a (q 0).1)
  exact (q i).2 hi

theorem small_cover {B : Bitstream M} (s : Small B) (j : Index M) :
    ∃ U : M, OpenBits ωₘ U ∧ OpenBound ωₘ U (num 1) j.v ∧
      ∀ a : Bitstream M, a.v ∈ₘ U ↔ OpenAt B j a := by
  obtain ⟨U,u,e⟩ := region_set (P:=OpenAt B j)
    (fun a => openD (RV.const _) (Num.const _) a)
  refine ⟨U,prefix_open_iff.mpr ⟨u,?_⟩,(prefix_cost_iff j.ok).mpr ?_,e⟩
  · intro x hx
    let a : Bitstream M := ⟨x,power_spec.mp (u _ hx)⟩
    obtain ⟨i,t⟩ := (covered _ _ _).mp ((e a).mp hx)
    exact ⟨_,i.ok,fun y hy g =>
      (e ⟨y,hy⟩).mpr (stage_open _ (stageL B j i a _ (agree_bits.mpr g) t))⟩
  · intro k L hk l c
    let n : Index M := ⟨k,hk⟩
    obtain ⟨m,v,h⟩ := uniform_stage B j n L (fun a b => (e a).mp (c _ a.sub b))
    obtain ⟨V,_,r⟩ := region_set (stageR B j m)
    have t : CylinderIn ωₘ k L V := fun x hx g => (r ⟨x,hx⟩).mpr (h _ g)
    refine pad_cost m.ok (le_sub v) l j.ok t ?_
    intro T d p
    refine slots s j m d ?_
    intro a ha
    have q := power_spec.mp (d _ ha)
    exact (r a).mp (p _ a.sub ⟨_,ha,fun z => ⟨fun hz => ⟨hz,q _ hz⟩,And.left⟩⟩)

theorem conull {B : Bitstream M} (s : Small B) :
    ∃ E : M, Sub E (power ωₘ) ∧ FairAE ωₘ (fun z => z ∈ₘ E) ∧
      ∀ a : Bitstream M, a.v ∈ₘ E ↔ ¬AllOpen B a := by
  obtain ⟨E,d,q⟩ := region_set (P:=fun a => ¬AllOpen B a)
    (fun h => (allOpenD (RV.const _) h).neg)
  refine ⟨E,d,?_,q⟩
  intro j hj
  let i : Index M := ⟨j,hj⟩
  obtain ⟨U,u,c,e⟩ := small_cover s i
  refine ⟨U,u,?_,c⟩
  intro z hz g
  let a : Bitstream M := ⟨z,hz⟩
  exact (e a).mpr ((not_not.mp (mt (q a).mpr g)) i)

end InvariantsUniversality.Internal884.Bind
