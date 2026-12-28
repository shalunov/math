import IU4101RichTagMatch
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Rich
open IU823FO IU4101ChartLift IU4101Chart IU4101LimitLocation
open IU4101InternalCollapse IU4102.Native IU4103
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4000000
variable {A : WiringData M} {a W I F U D F' U' D' i j R : M.obj}


def BranchTogether (A : WiringData M) (R i p q : M.obj) (n : N M) :=
  ∃ k l, Branch A i p n k ∧ Branch A i q n l ∧ Link R (rung A.L i n) k l

theorem branch_together_d (A : WiringData M) (R i p q : M.obj) :
    IU823FO.D (base M) (fun x => BranchTogether A R i p q (asN M x)) := by
  apply IU823FO.D.exN
  apply IU823FO.D.exN
  let n := Num.norm (V.root M).up.up
  let k := Num.norm (V.last (base M)).up
  let l := Num.norm (V.last (base M).up)
  exact (branch_d A (V.const i) (V.const p) n k).and
    ((branch_d A (V.const i) (V.const q) n l).and
      ((k.cp l).v.mem ((V.const R).rd (rung_code A.L i n))))

theorem limit_reflect (lay : Layout A a W)
    (X : Realized A a W I F U D) (Y : Realized A a W I F' U' D')
    (ii : i ∈ I) (li : IU4102.lim i)
    (prev : ∀ r, r ∈ i → TagMatch A R U U' r)
    {k l : N M} (lim : LimitRule A R i D D' k l) :
    rawPath i U k = rawPath i U' l := by
  have u := (X.path ii li k).1
  have v := (Y.path ii li l).1
  have each (n : N M) :
      read M (rawPath i U k) n.v = read M (rawPath i U' l) n.v := by
    obtain ⟨d,e,bk,bl,link⟩ := lim n
    have rt := ladderRankBelow lay.lad (lay.on_ladder (X.bound i ii) li n)
    exact (read_old u (X.coordinate lay ii li bk)).trans
      (((prev _ rt d e).mp link).1.trans (read_old v (Y.coordinate lay ii li bl)).symm)
  apply graphValUnique lay.H u v
  intro n x
  constructor
  · intro nx
    have nw := (typed u nx).1
    have e := (each ⟨n,nw⟩).symm.trans (read_old u nx)
    exact e ▸ legal_read_old v nw
  · intro nx
    have nw := (typed v nx).1
    have e := (each ⟨n,nw⟩).trans (read_old v nx)
    exact e ▸ legal_read_old u nw

/-- Induction on the actual ladder digits. Each child has the linked
preceding branch as parent, so the accumulated tags also match. -/
theorem limit_compare (lay : Layout A a W)
    (X : Realized A a W I F U D) (Y : Realized A a W I F' U' D')
    (ii : i ∈ I) (li : IU4102.lim i)
    (prev : ∀ r, r ∈ i → TagMatch A R U U' r)
    {k l : N M} (eq : rawPath i U k = rawPath i U' l) :
    LimitRule A R i D D' k l := by
  have ia := X.bound i ii
  have pm := (X.path ii li k).2.1
  have qm := (Y.path ii li l).2.1
  obtain ⟨Bad,bad⟩ := IU823FO.sep M.omega
    (branch_together_d A R i (rawPath i D k) (rawPath i D' l)).neg
  intro m
  apply Classical.byContradiction
  intro fail
  obtain ⟨t,tb,mn⟩ := lay.H.2.1 Bad (fun z => z m.v
    ((bad m.v).mpr ⟨m.ok,by rw [asN_v]; exact fail⟩))
  obtain ⟨tw,no⟩ := (bad t).mp tb
  let n : N M := ⟨t,tw⟩
  have nw : asN M t = n := asN_v n
  rw [nw] at no
  apply no
  obtain ⟨d,bd⟩ := lay.branch_slot ia li pm n
  obtain ⟨e,be⟩ := lay.branch_slot ia li qm n
  have ri := ladderRankBelow lay.lad (lay.on_ladder ia li n)
  have ra := lay.ha.1 i ia _ ri
  have x := X.coordinate lay ii li bd
  have y := Y.coordinate lay ii li be
  have xy := unique (Y.path ii li l).1 (eq ▸ x) y
  refine ⟨d,e,bd,be,(prev _ ri d e).mpr ⟨xy,?_⟩⟩
  intro j sj
  have dl := (lay.branch i _ ia li pm n d).mp bd
  have el := (lay.branch i _ ia li qm n e).mp be
  rcases natCases lay.H lay.hw t tw with zero|⟨s,sw,ss⟩
  · exact lay.orphans ra sj (physicalRootHasNoParent lay.space ia zero dl)
      (physicalRootHasNoParent lay.space ia zero el)
  · let v : N M := ⟨s,sw⟩
    have earlier : BranchTogether A R i (rawPath i D k) (rawPath i D' l) v :=
      Classical.byContradiction (fun f => mn s (succMem ss) ((bad s).mpr
        ⟨sw,by rw [show asN M s = v from asN_v v]; exact f⟩))
    obtain ⟨d',e',bd',be',link⟩ := earlier
    have dl' := (lay.branch i _ ia li pm v d').mp bd'
    have el' := (lay.branch i _ ia li qm v e').mp be'
    exact lay.parents ra sj (physicalLocationParent lay.H ia tw sw ss dl dl')
      (physicalLocationParent lay.H ia tw sw ss el el') link

end IU4101Rich
