import RelayFiniteIterationCoherenceNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.InternalTree.SyntaxAll

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

private theorem successor_in_prefix {q n : V.obj} (nn : V.mem n V.omega)
    (h : V.mem (V.succ q) (V.succ n)) : V.mem q n :=
  ((V.mem_succ _ _).mp h).elim
    (fun r => (ord_mem V.omega_ord nn).1 _ r _ (at_top _ _)) (fun r => r ▸ at_top _ _)

private theorem next_unique {a b : V.obj} (h : IsNext V a b) : b = V.succ a :=
  V.laws.ext _ _ (fun _ => (h _).trans (V.mem_succ _ _).symm)

private theorem comp_uniqueness {A B j k q r : V.obj}
    (qm : V.Map q A B) (rm : V.Map r A B)
    (qj : ComposedGraph V j k q) (rj : ComposedGraph V j k r) :
    q = r := by
  apply V.laws.ext
  intro p
  constructor
  · intro qp
    obtain ⟨a,_,rfl⟩ := qm.1 _ qp
    exact (rj _ _).mpr ((qj _ _).mp qp)
  · intro rp
    obtain ⟨a,_,rfl⟩ := rm.1 _ rp
    exact (qj _ _).mpr ((rj _ _).mp rp)

/-- Two actual internally finite branch prefixes using the same
successor embedding graph agree at every stage they both contain. -/
theorem iteration_prefix_overlap
    {Levels Edges A init S n m P Q : V.obj}
    (lm : ∃ B, V.Map Levels V.omega B) (em : ∃ B, V.Map Edges V.omega B)
    (nn : V.mem n V.omega) (mm : V.mem m V.omega)
    (p : IterationPrefix V V.omega V.empty Levels Edges A init S n P)
    (q : IterationPrefix V V.omega V.empty Levels Edges A init S m Q) :
    ∀ i, V.mem i V.omega → ∀ f g, V.atPair P i f → V.atPair Q i g → f = g := by
  obtain ⟨_,l⟩ := lm
  obtain ⟨_,e⟩ := em
  obtain ⟨s,sn,pm,pzero,pe,pc⟩ := p
  obtain ⟨t,tm,qm,qzero,qe,qc⟩ := q
  have se := next_unique sn
  have te := next_unique tm
  subst s t
  refine V.induct (push P (V.env Q))
    (fun s => ∀ f g, V.atPair (s 1) (s 0) f → V.atPair (s 2) (s 0) g → f = g)
    (by sets16410) ?_ ?_
  · intro f g pf qg
    exact ((map_at pm pzero).symm.trans (map_at pm pf)).symm.trans
      ((map_at qm qzero).symm.trans (map_at qm qg))
  · intro i ii ih f g pf qg
    change V.atPair P (V.succ i) f at pf
    change V.atPair Q (V.succ i) g at qg
    have n_i := successor_in_prefix nn (pair_domain pm pf).1
    have m_i := successor_in_prefix mm (pair_domain qm qg).1
    obtain ⟨i',j,t,j',next,pj,et,pj',cp⟩ := pc _ n_i
    obtain ⟨i'',k,u,k',next',qk,eu,qk',cq⟩ := qc _ m_i
    have e1 := next_unique next
    have e2 := next_unique next'
    subst i' i''
    have jk := ih _ _ pj qk
    have tu := (map_at e et).symm.trans (map_at e eu)
    have jf := (map_at pm pj').symm.trans (map_at pm pf)
    have kg := (map_at qm qk').symm.trans (map_at qm qg)
    subst k u j' k'
    obtain ⟨B,f',lb,pf',fe⟩ := pe _ (pair_domain pm pf).1
    obtain ⟨B',g',lb',qg',ge⟩ := qe _ (pair_domain qm qg).1
    have bb := (map_at l lb).symm.trans (map_at l lb')
    have ff := (map_at pm pf').symm.trans (map_at pm pf)
    have gg := (map_at qm qg').symm.trans (map_at qm qg)
    subst B' f' g'
    exact comp_uniqueness (elementary_code.mp fe).1 (elementary_code.mp ge).1 cp cq

/-- One actual original internal omega-indexed family of the coherent
cumulative maps on an already supplied branch of elementary successors.
This is not existence of that branch or its limit realization. -/
theorem cumulative_maps_on_actual_omega_branch
    {Levels Edges A init S B E : V.obj}
    (lm : V.Map Levels V.omega B) (em : V.Map Edges V.omega E)
    (first : Elementary V A (V.app Levels V.empty) init)
    (step : ∀ q, V.mem q V.omega →
      Elementary V (V.app Levels q) (V.app Levels (V.succ q)) (V.app Edges q))
    (bounds : ∀ q, V.mem q V.omega → ∀ f, V.Map f A (V.app Levels q) → V.mem f S) :
    ∃ Q, V.Map Q V.omega S ∧ V.app Q V.empty = init ∧
      (∀ i, V.mem i V.omega → Elementary V A (V.app Levels i) (V.app Q i)) ∧
      ∀ i, V.mem i V.omega →
        ComposedGraph V (V.app Q i) (V.app Edges i) (V.app Q (V.succ i)) := by
  let params := push V.omega (push V.empty (push Levels (push Edges (push A (push init (V.env S))))))
  have defn : V.D (fun s => ∃ P,
      IterationPrefix V (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 11) (s 0) P ∧ V.atPair P (s 0) (s 1)) := by
    have f : Uniform (fun M s => ∃ P,
        IterationPrefix M (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 11) (s 0) P ∧ M.atPair P (s 0) (s 1)) := by
      repeat first | apply iteration_prefix_form | apply entryF | apply con | apply exF
    obtain ⟨φ,hh⟩ := f
    exact ⟨φ,hh V⟩
  obtain ⟨Q,q⟩ := V.relate V.omega S params (fun s => ∃ P, IterationPrefix V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0) P ∧ V.atPair P (s 0) (s 1)) defn
  change V.Rel V.omega S Q (fun i j => ∃ P, IterationPrefix V V.omega V.empty Levels Edges A init S i P ∧
    V.atPair P i j) at q
  obtain ⟨qm,rows⟩ := q.map (by
    intro i ii
    obtain ⟨P,p⟩ := finite_actual_iteration_prefix lm em first step bounds i ii
    have ps := p
    obtain ⟨s,sn,pm,_,_,_⟩ := p
    have is : V.mem i s := (next_unique sn).symm ▸ at_top V i
    refine ⟨_,(pm.2 _ is).1,⟨P,ps,(pm.2 _ is).2⟩,?_⟩
    rintro j _ ⟨T,t,ij⟩
    exact iteration_prefix_overlap ⟨B,lm⟩ ⟨E,em⟩ ii ii t ps _ ii _ _ ij (pm.2 _ is).2)
  have z := V.laws.infinity.1.1
  have qzero : V.app Q V.empty = init := by
    obtain ⟨P,pp,hit⟩ := rows _ z
    obtain ⟨s,sn,m,ip,_,_⟩ := pp
    exact (map_at m hit).symm.trans (map_at m ip)
  refine ⟨Q,qm,qzero,?_,?_⟩
  · intro i ii
    obtain ⟨P,pp,hit⟩ := rows _ ii
    obtain ⟨s,sn,m,_,all,_⟩ := pp
    have is : V.mem i s := (next_unique sn).symm ▸ at_top V i
    obtain ⟨L,j,l,jh,jr⟩ := all _ is
    have le := map_at lm l
    have je := (map_at m jh).symm.trans (map_at m hit)
    subst L j
    exact elementary_code.mp jr
  · intro i ii
    have si := V.laws.infinity.1.2 _ ii
    obtain ⟨P,pp,hit⟩ := rows _ si
    obtain ⟨R,rr,old⟩ := rows _ ii
    have pkeep := pp
    obtain ⟨t,tn,pm,_,_,acts⟩ := pp
    obtain ⟨r,j,k,j',rn,pj,ek,pj',rel⟩ := acts _ (at_top _ _)
    have re := next_unique rn
    subst r
    have k_eq := map_at em ek
    have j'_eq := (map_at pm pj').symm.trans (map_at pm hit)
    have j_eq := iteration_prefix_overlap ⟨B,lm⟩ ⟨E,em⟩ si ii pkeep rr _ ii _ _ pj old
    subst j k j'
    exact rel

end IU13B2.Dyadic.InternalTree.Loom
