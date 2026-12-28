import WireRank1634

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

variable {p : GateFrame M a b Y} (d : GateRows p Z S I J K H)

include U d in
theorem GateRows.grade : ∃ F ∈ p.T, Graded a F (GateWires M p.ptr I) := by
  obtain ⟨_,m,f,l⟩ := d.flatten U
  obtain ⟨F,t,h,o⟩ := lift_rank U p m f
  have e := ((p.ranks.2 _).mp t).2
  refine ⟨_,t,?_⟩
  intro u _ v _ w x _ y _ n k
  rcases (rel_mem.mp w).2.2 with ⟨rfl,_,j,b⟩|⟨i,j,r,r',z,z',_,_,g,g',a,c⟩
  · exact o _ _ k _ n ⟨_,j,_,omega_zero,b⟩
  obtain ⟨_,_,_,_,_,u,_,_,q,_,m,_⟩ := d.rows i j
  obtain rfl := func_single d.fi u a
  have y' := ((p.ranks.2 _).mp (pair_mem_prod.mp (d.fh.1 q)).2).2
  obtain ⟨_,s,_⟩ := y'.2 _ r'
  obtain ⟨_,b,_⟩ := y'.2 _ z'
  obtain rfl := func_single e n (h _ _ _ _ g (l _ _ _ _ q s))
  obtain rfl := func_single e k (h _ _ _ _ g' (l _ _ _ _ q b))
  exact m _ r' _ z' c _ (pair_mem_prod.mp (y'.1 s)).2 _ (pair_mem_prod.mp (y'.1 b)).2 s b

include U d in
set_option maxHeartbeats 5200000 in
theorem GateRows.evaluations (y' : Below M Y b) (hx : x ∈ Y) (hy : y ∈ Y) :
    ∃ G ∈ M, IsFunc omega Y G ∧
      ∀ i ∈ omega, ∃ W L R A D,
        pair i W ∈ I ∧ pair i L ∈ J ∧ pair i R ∈ K ∧ pair i A ∈ S ∧ pair i D ∈ G ∧
        GateLaw omega W L R D (· ∈ x) (· ∈ y) ∧ (∅ ∈ D ↔ pair x y ∈ A) := by
  let E := relation omega Y (fun n D =>
    ∃ W ∈ p.V, ∃ L ∈ p.V, ∃ R ∈ p.V, pair n W ∈ I ∧ pair n L ∈ J ∧ pair n R ∈ K ∧
      GateLaw omega W L R D (· ∈ x) (· ∈ y))
  have u := (((((two d.mi d.mj).cons d.mkMem).cons p.mat.1).cons
    (U.down p.pow.1 hx)).cons (U.down p.pow.1 hy)).cons p.wm
  have v := (u.cons p.pow.1).cons p.wm
  have em : E ∈ M := relation_mem U p.wm p.pow.1 u (by unfold GateLaw; space_def U v)
  obtain ⟨G,gm,g,h⟩ := space_pick U p.wm p.pow.1 em (by
    intro i n
    obtain ⟨_,_,_,_,_,r,l,w,_,_,_,e⟩ := d.rows _ n
    obtain ⟨_,t,q,_⟩ := e _ hx _ hy
    exact ⟨_,t,rel_mem.mpr ⟨n,t,_,(pair_mem_prod.mp (d.fi.1 r)).2,_,
      (pair_mem_prod.mp (d.fj.1 l)).2,_,(pair_mem_prod.mp (d.fk.1 w)).2,r,l,w,q⟩⟩)
    p.ord p.bm y'
  refine ⟨_,gm,g,?_⟩
  intro i n
  obtain ⟨_,_,_,_,_,r,l,w,z,q,k,e⟩ := d.rows _ n
  obtain ⟨_,t,_⟩ := g.2 _ n
  obtain ⟨_,_,_,_,_,_,_,_,a,b,c,m⟩ := rel_mem.mp (h t)
  obtain rfl := func_single d.fi a r
  obtain rfl := func_single d.fj b l
  obtain rfl := func_single d.fk c w
  obtain ⟨_,_,j,o⟩ := e _ hx _ hy
  have u := k.order ((p.ranks.2 _).mp (pair_mem_prod.mp (d.fh.1 z)).2).2
  exact ⟨_,_,_,_,_,r,l,w,q,t,m,(gates_unique u j m
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)).trans o⟩

end IU1634.Internal
