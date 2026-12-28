import GradedWires1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (U : Space M) {X Y Z W D A B E P G K F S H I L R J Q V T C O a b c n i j k m x y z w : ZFSet.{u}}
variable (p : GateFrame M a b Y)

include U p in
set_option maxHeartbeats 4800000 in
theorem wire_answer (gm : G ∈ M) (g : IsFunc omega Y G) (am : A ∈ M) (hx : x ∈ Y) (hy : y ∈ Y) :
    ∃ S ∈ Y, (∅ ∈ S ↔ pair x y ∈ A) ∧
      (∀ u ∈ omega, ¬ UsedWire p.ptr u → u ≠ ∅ → u ∈ S) ∧
      (∀ i n u D, Wire p.ptr i n u → pair i D ∈ G → (u ∈ S ↔ n ∈ D)) := by
  let S := ZFSet.sep (fun u => ((u ≠ ∅ ∨ pair x y ∈ A) ∧ ¬ UsedWire p.ptr u) ∨
    ∃ i ∈ omega, ∃ n ∈ omega, ∃ D ∈ Y, Wire p.ptr i n u ∧ pair i D ∈ G ∧ n ∈ D) omega
  have t := ((((((two am gm).cons p.pm).cons (U.down p.pow.1 hx)).cons (U.down p.pow.1 hy)).cons
    p.pow.1).cons p.wm).cons (U.down p.wm omega_zero)
  have sm : S ∈ M := coded U p.wm t (by
    unfold UsedWire Wire
    space_def U t
    all_goals first | exact input.up.up | exact input.up.up.up)
  refine ⟨S,(p.pow.2 _).mpr ⟨sm,fun _ m => (mem_sep.mp m).1⟩,?_,
    fun _ h m k => mem_sep.mpr ⟨h,.inl ⟨.inl k,m⟩⟩,?_⟩
  · refine ⟨fun m => ?_,fun e => mem_sep.mpr ⟨omega_zero,.inl ⟨.inr e,p.root_free⟩⟩⟩
    rcases (mem_sep.mp m).2 with ⟨n,_⟩|⟨_,_,_,_,_,_,l,_⟩
    · exact n.resolve_left (fun f => f rfl)
    exact (p.reserved _ l).elim
  intro i n u D k l
  obtain ⟨s,h⟩ := pair_mem_prod.mp (p.addr.1.1 k)
  obtain ⟨a,b⟩ := pair_mem_prod.mp s
  refine ⟨fun m => ?_,fun e => mem_sep.mpr ⟨h,.inr
    ⟨_,a,_,b,_,(pair_mem_prod.mp (g.1 l)).2,k,l,e⟩⟩⟩
  rcases (mem_sep.mp m).2 with ⟨_,d⟩|⟨_,_,_,_,_,_,w,m,e⟩
  · exact (d ⟨_,a,_,b,k⟩).elim
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (p.addr.2 _ _ _ k w)
  exact func_single g m l ▸ e

include U p in
theorem inner_gate (t : Wire p.ptr i n z) (e : IsFunc omega p.V I)
    (w : pair i W ∈ I) (l : pair i L ∈ J) (r : pair i R ∈ K)
    (j : IsFunc omega p.V J) (k : IsFunc omega p.V K)
    (h : GateLaw omega W L R D (· ∈ x) (· ∈ y))
    (a : ∀ n u, Wire p.ptr i n u → (u ∈ S ↔ n ∈ D)) :
    z ∈ S ↔ ¬ ∃ u ∈ omega,
      (pair z u ∈ GateWires M p.ptr I ∧ u ∈ S) ∨
      (pair z u ∈ InputWires M p.ptr J ∧ u ∈ x) ∨ (pair z u ∈ InputWires M p.ptr K ∧ u ∈ y) := by
  have wm := U.down p.mat.1 (pair_mem_prod.mp (e.1 w)).2
  have lm := U.down p.mat.1 (pair_mem_prod.mp (j.1 l)).2
  have rm := U.down p.mat.1 (pair_mem_prod.mp (k.1 r)).2
  rw [a _ _ t,h _ (pair_mem_prod.mp (pair_mem_prod.mp (p.addr.1.1 t)).1).2]
  apply not_congr
  constructor
  · rintro ⟨m,u,⟨q,d⟩|b⟩
    · obtain ⟨v,m,g⟩ := p.slot (pair_mem_prod.mp (e.1 w)).1 u
      exact ⟨v,m,.inl ⟨(p.link e w wm t m).mpr ⟨_,u,g,q⟩,(a _ _ g).mpr d⟩⟩
    exact ⟨_,u,.inr (by rw [p.input j l lm t u,p.input k r rm t u]; exact b)⟩
  rintro ⟨m,u,⟨q,d⟩|b⟩
  · obtain ⟨_,a',g,y⟩ := (p.link e w wm t u).mp q
    exact ⟨_,a',.inl ⟨y,(a _ _ g).mp d⟩⟩
  exact ⟨_,u,.inr (by rw [← p.input j l lm t u,← p.input k r rm t u]; exact b)⟩

end IU1634.Internal
