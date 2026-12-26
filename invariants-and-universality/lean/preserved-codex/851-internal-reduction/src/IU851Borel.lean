import IU851Sets
open IU16410 IU823FO
noncomputable section
namespace IU851
universe u
variable {M : Model.{u}}
open Classical

theorem borel_space (M : Model.{u}) : Borel M (C M) := by
  refine ⟨fun _ h => h,fun _ h => h.basic 0 M.empty _ (empty_sub _) ?_⟩
  intro x
  exact ⟨fun hx => ⟨hx,fun i e => (lt0 i e).elim⟩,And.left⟩

theorem borel_complement {A : M.obj} (a : Borel M A) :
    Borel M (compl M (C M) A) :=
  ⟨fun x h => ((mem_compl _ _ x).mp h).1,fun D h => h.neg A (a.2 D h)⟩

theorem borel_empty (M : Model.{u}) : Borel M M.empty := by
  have he : compl M (C M) (C M) = M.empty :=
    M.ext _ _ fun x => ⟨fun h => (fun u => (u.2 u.1).elim)
      ((mem_compl _ _ x).mp h),fun h => (M.empty_spec x h).elim⟩
  rw [←he]
  exact borel_complement (borel_space M)

theorem two_values (A B : M.obj) :
    ∃ s, GraphOn M M.omega s ∧
    ∀ i : N M, read M s i.v = if i.v = M.empty then A else B := by
  let f (x : M.obj) := if x = M.empty then A else B
  have d : V (base M) f := V.ite ((V.root M).eq (V.const M.empty))
    (V.const A) (V.const B)
  obtain ⟨s,hs⟩ := replace M.omega ((V.root M).ord d)
  have spec (x : M.obj) (h : M.mem x M.omega) : read M s x = f x :=
    graph_read (P:=fun x => M.mem x M.omega) (g:=f) hs h rfl
  refine ⟨s,fun t => (hs t).trans ?_,fun i => spec _ i.ok⟩
  exact exists_congr fun x => and_congr_right fun h => by rw [spec x h]

theorem borel_union {A B : M.obj} (a : Borel M A) (b : Borel M B) :
    Borel M (cup M A B) := by
  refine ⟨fun x h => ((mem_cup A B x).mp h).elim (a.1 x) (b.1 x),?_⟩
  intro D h
  obtain ⟨s,hs,r⟩ := two_values (M:=M) A B
  apply h.union s
  · refine ⟨hs,fun i => ?_⟩
    rw [r]
    split
    · exact a.2 D h
    · exact b.2 D h
  intro x
  rw [mem_cup]
  constructor
  · rintro (u|u)
    · exact ⟨0,by rw [r,ite_eq_left (show (0 : N M).v = M.empty from rfl)]; exact u⟩
    · exact ⟨1,by rw [r,ite_eq_right (show (1 : N M).v ≠ M.empty from one_ne_zero M)]; exact u⟩
  · rintro ⟨i,u⟩
    rw [r] at u
    split at u
    · exact .inl u
    · exact .inr u

theorem borel_diff {A B : M.obj} (a : Borel M A) (b : Borel M B) :
    Borel M (compl M A B) := by
  have e : compl M A B = compl M (C M) (cup M (compl M (C M) A) B) := by
    apply M.ext
    intro x
    rw [mem_compl,mem_compl,mem_cup,mem_compl]
    constructor
    · rintro ⟨ha,hb⟩
      exact ⟨a.1 _ ha,fun h => h.elim (fun p => p.2 ha) hb⟩
    · rintro ⟨hx,h⟩
      exact ⟨Classical.byContradiction fun hn => h (.inl ⟨hx,hn⟩),fun m => h (.inr m)⟩
  rw [e]
  exact borel_complement (borel_union (borel_complement a) b)

theorem borel_meet {A B : M.obj} (a : Borel M A) (b : Borel M B) :
    Borel M (meet M A B) := by
  have e : meet M A B = compl M A (compl M (C M) B) := by
    apply M.ext
    intro x
    rw [mem_meet,mem_compl,mem_compl]
    exact and_congr_right fun m => ⟨fun k n => n.2 k,fun k =>
      Classical.byContradiction fun n => k ⟨a.1 x m,n⟩⟩
  rw [e]
  exact borel_diff a (borel_complement b)

theorem lower_zero (n d : N M) : ¬ Below M M.empty n d :=
  fun h => h.elim (fun k => one_ne_zero M k.1.symm) (fun k => M.empty_spec _ k.2)

theorem positive_lower {x : M.obj} (v : UnitValue M x) (ne : x ≠ M.empty) :
    ∃ n d : N M, d ≠ 0 ∧ Below M x n d := by
  by_cases eq : x = M.one
  · exact ⟨0,1,sn 0,.inl ⟨eq,IU823FO.next 0⟩⟩
  obtain ⟨u,hu⟩ : ∃ u, M.mem u x := by
    apply Classical.byContradiction
    intro h
    exact ne (M.ext _ _ fun t =>
      ⟨fun e => (h ⟨t,e⟩).elim,fun e => (M.empty_spec _ e).elim⟩)
  obtain ⟨n,d,rfl,lt⟩ := ((v.resolve_left ne).resolve_left eq).1 u hu
  exact ⟨n,d,fun e => lt0 n (e ▸ lt),.inr ⟨eq,hu⟩⟩

theorem plus_zero_unique {x y z : M.obj} (h : Adds M x y z) (e : y = M.empty) : z = x := by
  rcases h with ⟨a,b⟩|⟨_,b⟩|⟨_,n,_⟩
  · exact b.trans (e.trans a.symm)
  · exact b
  · exact (n e).elim

theorem mul_zero (M : Model.{u}) (i : N M) : times M 0 i = 0 := by
  have step : Step (M:=M) (fun _ j => plus j 0) := fun _ j => j.add (Num.const _)
  apply D.ind (r:=fun i => times M 0 i = 0) _ (iter_zero _ step) _ i
  · unfold times; apply Num.eq _ (Num.const _); apply Num.iter <;> fd
  intro i ih
  unfold times at *
  rw [iter_succ _ step,p0,ih]

theorem add_to_zero {x y : M.obj} (hx : UnitValue M x) (hy : UnitValue M y)
    (h : Adds M x y M.empty) : x = M.empty := by
  rcases h with ⟨a,_⟩|⟨_,a⟩|⟨nx,ny,h⟩
  · exact a
  · exact a.symm
  obtain ⟨c,d,cd,h2⟩ := positive_lower hy ny
  have aux {w : M.obj} (v : UnitValue M w) (hw : w ≠ M.empty) :
      ∃ i j : N M, j ≠ 0 ∧ Below M w i j ∧ 0 < i := by
    by_cases e : w = M.one
    · exact ⟨1,S 1,sn 1,.inl ⟨e,IU823FO.next 1⟩,IU823FO.next 0⟩
    obtain ⟨n,m,_,u⟩ := positive_lower v hw
    obtain ⟨k,l,t,lt⟩ := ((v.resolve_left hw).resolve_left e).2.2.1 _ _ u
    have kl : k < l := by
      obtain ⟨p,q,r,s⟩ := ((v.resolve_left hw).resolve_left e).1 _ ((t.resolve_left
        (fun i => e i.1)).2)
      obtain ⟨i,j⟩ := op_inj (M:=M) r
      rw [N.ext i,N.ext j]
      exact s
    refine ⟨k,l,fun r => lt0 k (r ▸ kl),t,?_⟩
    rcases zle k with z|z
    · rw [←z,mul_zero] at lt
      exact (lt0 _ lt).elim
    · exact z
  obtain ⟨a',b',hb,ha',pa⟩ := aux hx nx
  have step (i : N M) : Step (M:=M) (fun _ j => plus j i) :=
    fun _ j => j.add (Num.const _)
  have ms (i j : N M) : times M i (S j) = plus (times M i j) i := iter_succ _ (step i) _
  have mp (i j : N M) (hi : 0 < i) (hj : j ≠ 0) : 0 < times M i j := by
    rcases casesN j with z|⟨r,rfl⟩
    · exact (hj z).elim
    rw [ms]
    exact tll hi (leQ _ _)
  have ps' : 0 < plus (times M a' d) (times M c b') := tll (mp _ _ pa cd) (leP _ _)
  apply False.elim
  apply lower_zero 0 1
  apply (h 0 1 (sn 0)).mpr
  refine ⟨a',b',c,d,hb,cd,ha',h2,?_⟩
  rw [mul_zero]
  exact mp _ _ (IU823FO.next 0) (ne_of_lt ps').symm
end IU851
