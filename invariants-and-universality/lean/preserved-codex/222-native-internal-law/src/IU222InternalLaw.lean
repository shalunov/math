import IU222Scope
open IU16410 IU823FO Classical
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

theorem choose_codes (ad : AD M) (R : N M → Fn M → Prop)
    (d : D (base M).up.up (fun a => R (val M a.1.2 0) (val M a.2)))
    (h : ∀ n, ∃ q, Inside q ∧ R n q) :
    ∃ s, ∀ n : N M, R n (val M (read M s n.v)) := by
  let B := M.power (M.power (M.power M.omega))
  obtain ⟨W,e⟩ := sep (M.power (M.power B)) (p:=fun z => ∃ f g,
    z=M.ordered f g ∧ Graph (val M f) f ∧ Graph (val M g) g ∧
    ¬ R (val M f 0) (val M g)) (by fg)
  have legal : ∀ z, M.mem z W → ∃ p q, pairPlay (M:=M) p q z := by
    intro z hz
    obtain ⟨f,g,u,p,q,_⟩ := ((e _).mp hz).2
    exact ⟨_,_,f,g,p,q,u⟩
  have eq (p q : Fn M) (hp : Inside p) (hq : Inside q) :
      (∃ z, pairPlay p q z ∧ M.mem z W) ↔ ¬ R (p 0) q := by
    constructor
    · rintro ⟨_,⟨f,g,u,v,rfl⟩,hz⟩
      obtain ⟨_,_,a,_,_,b⟩ := ((e _).mp hz).2
      obtain ⟨rfl,rfl⟩ := op_inj (M:=M) a
      rwa [u.fun_eq,v.fun_eq] at b
    intro b
    obtain ⟨f,u⟩ := hp
    obtain ⟨g,v⟩ := hq
    refine ⟨_,⟨f,g,u,v,rfl⟩,(e _).mpr ⟨?_,f,g,rfl,by rwa [u.fun_eq],
      by rwa [v.fun_eq],by rwa [u.fun_eq,v.fun_eq]⟩⟩
    have a : M.mem f B := graph_bound u
    have c : M.mem g B := graph_bound v
    apply (M.power_spec _ _).mpr
    intro z hz
    rcases (M.pair_spec _ _ _).mp hz with rfl|rfl <;>
      apply (M.power_spec _ _).mpr <;> intro y hy <;>
      rcases (M.pair_spec _ _ _).mp hy with rfl|rfl <;> assumption
  rcases ad W legal with ⟨s,hs,w⟩|⟨s,hs,w⟩
  · obtain ⟨q,hq,u⟩ := h (s (cp 0 0))
    obtain ⟨_,rfl⟩ := hs.repr
    obtain ⟨_,rfl⟩ := hq.repr
    rename_i a b
    let step := fun i t => cp t (cp (val M a (cp i t)) (val M b i))
    have st : Step step := by intro Γ A i j x y; unfold step; fd
    let z := iter 0 step
    let p := fun i => val M a (cp i (z i))
    have hp : Inside p := graph_exists (by unfold p z step; fx)
    have ht := hist_calc hp hq (c:=z) (graph_exists (by unfold z step; fx))
      (iter_zero _ st) (iter_succ _ st)
    have v := (eq p _ hp hq).mp ((w p _ hp hq (by simp only [ite_true,ht]; intro; rfl)).mpr trivial)
    exact (v (by unfold p z; rwa [iter_zero _ st])).elim
  obtain ⟨a,rfl⟩ := hs.repr
  let step := fun n i t => cp t (cp n (val M a (cp (cp i t) n)))
  let q := fun n i => val M a (cp (cp i (iter 0 (step n) i)) n)
  have dq : FnV (base M) (fun t => q (asN M t)) := by unfold FnV q step; fx
  obtain ⟨s,e⟩ := seq_exists M (f:=fun n => graphOf (q n)) dq.graph
  refine ⟨s,fun n => ?_⟩
  have hn : Inside (fun _ : N M => n) := graph_exists (by fo)
  have hq : Inside (q n) := graph_exists (by unfold q step; fx)
  have st : Step (step n) := by intro Γ A i j x y; unfold step; fd
  have ht := hist_calc hn hq (c:=iter 0 (step n)) (graph_exists (by unfold step; fx))
    (iter_zero _ st) (iter_succ _ st)
  rw [e,hq.graph.fun_eq]
  exact byContradiction fun z => (w _ _ hn hq
    (by simp only [ite_false,ht]; intro; rfl)).mp ((eq _ _ hn hq).mpr z)

def packed (M : Model.{u}) (e A L W U T X : M.obj) (v : N M) :=
  cp (if M.mem v.v A then 1 else 0) (cp (val M L v)
    (cp (asN M (read M e (read M U v.v))) (cp (val M T v)
      (cp (if M.mem (hi v).v (read M W (lo v).v) then 1 else 0)
        (bit (row M X (lo v).v) (hi v))))))

def Ticket (M : Model.{u}) (I J e f : M.obj) (P : M.obj → M.obj → Prop)
    (k n : N M) (q : Fn M) :=
  ∃ A L W U T X,
      q = packed M e A L W U T X ∧ Budget M A L W (S (plus k n)) ∧
      (∀ j : N M, M.mem j.v A → Sites M I U T j (val M L j)) ∧
      ∀ z r, M.mem z J → read M f z=n.v → Rows M I r → ¬ P z r →
        ∃ j : N M, M.mem j.v A ∧ Hit M U T X r j (val M L j)

theorem chosen_covers (ad : AD M) {I J f : M.obj}
    (inj : ∀ i j, M.mem i J → M.mem j J → read M f i = read M f j → i=j)
    (e : M.obj) (P : M.obj → M.obj → Prop) (d : D (base M).up (fun t => P t.1 t.2))
    (h : ∀ j, M.mem j J → Typical M I (P j)) (k : N M) :
    ∃ s, ∀ n : N M, Ticket M I J e f P k n (val M (read M s n.v)) := by
  apply choose_codes ad (Ticket M I J e f P k)
  · unfold Ticket packed row
    repeat' first | with_reducible apply d_sites | with_reducible apply d_hit |
      with_reducible apply d_budget | fc1
    apply D.pull (B:=(base M).up.up.up.up.up.up.up.up.up.up) (r:=fun t => (t.1.2,t.2)) d
    intro v hv
    rcases hv with rfl|⟨w,hw,rfl⟩
    · exact .inl rfl
    rcases hw with rfl|⟨z,rfl⟩
    · exact .inr ⟨_,.inl rfl,rfl⟩
    · exact Ctx.param _ _
  intro n
  have ch : Cover M I (fun r => ∃ z, M.mem z J ∧ read M f z=n.v ∧ ¬ P z r) (S (plus k n)) := by
    by_cases a : ∃ z, M.mem z J ∧ read M f z=n.v
    · obtain ⟨z,hz,hf⟩ := a
      apply Null.subset (h z hz)
      rintro r _ ⟨y,hy,he,v⟩
      rwa [inj _ _ hz hy (hf.trans he.symm)]
    · exact ⟨M.empty,M.empty,M.empty,M.empty,M.empty,M.empty,
        ⟨fun _ v => (M.empty_spec _ v).elim,fun _ _ v => (M.empty_spec _ v).elim⟩,
        fun _ v => (M.empty_spec _ v).elim,fun _ _ ⟨z,b,c,_⟩ => (a ⟨z,b,c⟩).elim⟩
  obtain ⟨A,L,W,U,T,X,b,u,v⟩ := ch
  exact ⟨_,graph_exists (t:=packed M e A L W U T X) (by unfold packed row; fc),
    A,L,W,U,T,X,rfl,b,u,fun z r hz hf hr w => v r hr ⟨z,hz,hf,w⟩⟩

theorem simultaneous_of_ad (ad : AD M) {I J : M.obj}
    (ci : CountableIn M I) (cj : CountableIn M J)
    (P : M.obj → M.obj → Prop) (d : D (base M).up (fun t => P t.1 t.2))
    (h : ∀ j, M.mem j J → Typical M I (P j)) :
    Typical M I (fun r => ∀ j, M.mem j J → P j r) := by
  obtain ⟨e,ok,inj⟩ := ci
  obtain ⟨f,idx,u⟩ := cj
  intro k
  obtain ⟨s,H⟩ := chosen_covers ad u e P d h k
  let Z := fun n : N M => val M (read M s n.v)
  let D := fun i => pick M.empty (fun z => M.mem z I ∧ read M e z=i)
  have inv (z) (hz : M.mem z I) : D (asN M (read M e z)).v = z := by
    have r : (asN M (read M e z)).v = read M e z := by simp [asN,ok z hz]
    rw [r]
    exact pick_spec (p:=fun y => M.mem y I ∧ read M e y=read M e z)
      ⟨hz,rfl⟩ (fun _ v => inj _ _ v.1 hz v.2)
  obtain ⟨a,ea⟩ := sep M.omega (p:=fun z => ∃ n j, z=(cp n j).v ∧
    lo (Z n j)=1) (by unfold Z; fu)
  have active (v : N M) : M.mem v.v a ↔ ∃ n j, v=cp n j ∧ lo (Z n j)=1 := by
    rw [ea,and_iff_right v.ok]
    exact ⟨fun ⟨n,j,r,g⟩ => ⟨n,j,N.ext r,g⟩,fun ⟨n,j,r,g⟩ => ⟨n,j,congrArg _ r,g⟩⟩
  obtain ⟨l,el⟩ := seq_exists M (f:=fun v => (lo (hi (Z (lo v) (hi v)))).v) (by unfold Z; fu)
  have len (n j) : val M l (cp n j) = lo (hi (Z n j)) := by rw [val,el,lo_cp,hi_cp,asN_v]
  let money := fun n j t => if t=plus k n then 1 else lo (hi (hi (hi (hi (Z n (cp j t))))))
  let label := fun n j t => hi (hi (hi (hi (hi (Z n (cp j t))))))
  obtain ⟨w,ew⟩ := seq_exists M (f:=fun v => (tape (money (lo v) (hi v))).v)
    (by apply RV.v; apply FnV.tape; unfold FnV money Z; fu)
  obtain ⟨x,ex⟩ := seq_exists M (f:=fun v => (tape (label (lo v) (hi v))).v)
    (by apply RV.v; apply FnV.tape; unfold FnV label Z; fu)
  have money_spec (n j t) : M.mem (N.v t) (read M w (cp n j).v) ↔ money n j t ≠ 0 := by
    rw [ew,lo_cp,hi_cp]
    exact (graph_exists (t:=money n j) (by unfold money Z; fu)).spec.2 _
  let addr := fun v : N M => Z (lo (lo v)) (cp (hi (lo v)) (hi v))
  obtain ⟨g,eg⟩ := seq_exists M (f:=fun v => D (lo (hi (hi (addr v)))).v)
    (by unfold D addr Z; apply V.pick (r:=fun v y => M.mem y I ∧
      read M e y=(lo (hi (hi (val M (read M s (lo (lo (asN M v))).v)
        (cp (hi (lo (asN M v))) (hi (asN M v))))))).v) (V.const _); fu)
  obtain ⟨b,eb⟩ := seq_exists M (f:=fun v => (lo (hi (hi (hi (addr v))))).v)
    (by unfold addr Z; fu)
  have zero (n j) (y : lo (Z n j)=1) :
      S (plus k n) ≤ val M l (cp n j) ∧ ∀ t, t < S (plus k n) →
        (M.mem t.v (read M w (cp n j).v) ↔ t=plus k n) := by
    obtain ⟨A,L,W,U,T,X,q,p,_⟩ := H n
    change Z n = _ at q
    simp only [q,packed,lo_cp] at y
    have z := p.1 j (by split at y; assumption; exact (nz y.symm).elim)
    refine ⟨by simpa only [len,q,packed,hi_cp,lo_cp] using z.1,fun t ht => ?_⟩
    rw [money_spec]
    simp [money,q,packed,z.2 t ht,nz]
  refine ⟨a,l,w,g,b,x,⟨?_,?_⟩,?_,?_⟩
  · intro v hv
    obtain ⟨n,j,rfl,y⟩ := (active _).mp hv
    obtain ⟨z,r⟩ := zero _ _ y
    exact ⟨le_of_lt (llt (leP _ _) (Sle.mp z)),fun t ht hy =>
      ne_of_lt (tll ht (leP _ _)) ((r t (trans ht (ltS.mpr (leP _ _)))).mp hy)⟩
  · intro v v' hv hv' lt
    obtain ⟨n,j,rfl,y⟩ := (active _).mp hv
    obtain ⟨m,i,rfl,y'⟩ := (active _).mp hv'
    obtain ⟨z,r⟩ := zero _ _ y
    obtain ⟨z',r'⟩ := zero _ _ y'
    rcases total n m with (rfl|a₁)|a₁
    · obtain ⟨A,L,W,U,T,X,q,p,_⟩ := H n
      change Z n = _ at q
      simp only [q,packed,lo_cp] at y y'
      have hj : M.mem j.v A := by split at y; assumption; exact (nz y.symm).elim
      have hi' : M.mem i.v A := by split at y'; assumption; exact (nz y'.symm).elim
      have ne : j ≠ i := fun e => ne_of_lt lt (congrArg _ e)
      have diff : ∃ t, t < val M L j ∧ t < val M L i ∧
          ¬ (M.mem t.v (read M W j.v) ↔ M.mem t.v (read M W i.v)) := by
        rcases total j i with (e|e)|e
        · exact (ne e).elim
        · exact p.2 _ _ hj hi' e
        · obtain ⟨t,a₂,b₂,c⟩ := p.2 _ _ hi' hj e
          exact ⟨t,b₂,a₂,fun v => c v.symm⟩
      obtain ⟨t,a₂,b₂,c⟩ := diff
      have hn : t ≠ plus k n := by
        rintro rfl
        exact c (iff_of_false ((p.1 _ hj).2 _ (next _)) ((p.1 _ hi').2 _ (next _)))
      refine ⟨t,?_,?_,?_⟩
      · simpa only [len,q,packed,hi_cp,lo_cp] using a₂
      · simpa only [len,q,packed,hi_cp,lo_cp] using b₂
      · simp [money_spec,money,q,packed,hn,nz,c]
    · have a₂ := strictR k a₁
      exact ⟨_,Sle.mp z,trans a₂ (Sle.mp z'),fun v => ne_of_lt a₂
        ((r' _ (trans a₂ (next _))).mp (v.mp ((r _ (next _)).mpr rfl)))⟩
    · have a₂ := strictR k a₁
      exact ⟨_,trans a₂ (Sle.mp z),Sle.mp z',fun v => ne_of_lt a₂
        ((r _ (trans a₂ (next _))).mp (v.mpr ((r' _ (next _)).mpr rfl)))⟩
  · intro v hv
    obtain ⟨n,j,rfl,y⟩ := (active _).mp hv
    obtain ⟨A,L,W,U,T,X,q,_,z,_⟩ := H n
    change Z n = _ at q
    simp only [q,packed,lo_cp] at y
    have c := z j (by split at y; assumption; exact (nz y.symm).elim)
    have row_eq (t) (ht : t < val M L j) :
        read M g (cp (cp n j) t).v = read M U (cp j t).v := by
      simp only [eg,addr,lo_cp,hi_cp,q,packed,inv _ (c.1 t ht)]
    simp only [len,q,packed,hi_cp,lo_cp]
    refine ⟨fun t ht => by rw [row_eq t ht]; exact c.1 t ht,?_⟩
    intro t v ht hv p r
    rw [row_eq _ ht,row_eq _ hv] at p
    apply c.2 t v ht hv p
    simpa only [val,eb,addr,q,packed,hi_cp,lo_cp,asN_v] using r
  · intro r hr bad
    apply byContradiction
    intro no
    apply bad
    intro z hz
    apply byContradiction
    intro hbad
    let n : N M := ⟨_,idx z hz⟩
    obtain ⟨A,L,W,U,T,X,q,_,v,c⟩ := H n
    change Z n = _ at q
    obtain ⟨j,hj,hh⟩ := c z r hz rfl hr hbad
    apply no
    refine ⟨cp n j,(active _).mpr ⟨n,j,rfl,by simp [q,packed,hj]⟩,?_⟩
    simp only [len,q,packed,hi_cp,lo_cp]
    intro t ht
    have xl : bit (row M x (cp n j).v) t = bit (row M X j.v) t := by
      rw [row,ex,lo_cp,hi_cp,view_eq,
        (graph_exists (t:=label n j) (by unfold label Z; fu)).bit_tape]
      simp only [label,q,packed,hi_cp,lo_cp,bit_bool]
    rw [xl]
    simp only [eg,val,eb,addr,q,packed,lo_cp,hi_cp,asN_v,inv _ ((v _ hj).1 t ht)]
    exact hh t ht

def insertBit (M : Model.{u}) (z x : M.obj) := M.sUnion (M.pair z (M.pair x x))

theorem inserted (M : Model.{u}) (z x y : M.obj) :
    M.mem y (insertBit M z x) ↔ M.mem y z ∨ y=x := by
  rw [insertBit,M.union_spec]
  constructor
  · rintro ⟨w,h,t⟩
    rcases (M.pair_spec _ _ _).mp h with rfl|rfl
    · exact .inl t
    · exact .inr (((M.pair_spec _ _ _).mp t).elim id id)
  · rintro (e|rfl)
    · exact ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),e⟩
    · exact ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),(M.pair_spec _ _ _).mpr (.inl rfl)⟩

theorem prefix_finite (n : N M) : FiniteIn M (M.power n.v) := by
  apply D.ind (r:=fun k => FiniteIn M (M.power k.v)) _ _ _ n
  · fb222
  · have e : M.power M.empty = single M M.empty := by
      apply M.ext; intro y
      rw [M.power_spec,single_mem]
      exact ⟨fun u => M.ext _ _ (fun z => ⟨u z,fun h => (M.empty_spec _ h).elim⟩),
        by rintro rfl; exact fun _ h => h⟩
    exact e.symm ▸ single_fin M M.empty
  rintro m ⟨l,f,k⟩
  obtain ⟨g,h⟩ := seq_exists M (f:=fun i => if i<l then read M f i.v else
    insertBit M (read M f (offset l i).v) m.v)
    (by unfold insertBit offset; repeat' first | with_reducible apply Num.pick | fu1)
  refine ⟨plus l l,g,fun z => ?_⟩
  rw [M.power_spec]
  have eq (x) : M.mem x (S m).v ↔ M.mem x m.v ∨ x=m.v := inserted _ _ _ _
  constructor
  · intro u
    obtain ⟨b,w⟩ := sep m.v (p:=fun x => M.mem x z) (by fo)
    obtain ⟨i,hi,rfl⟩ := (k b).mp ((M.power_spec _ _).mpr (fun x hx => ((w x).mp hx).1))
    by_cases p : M.mem m.v z
    · refine ⟨plus l i,strictR _ hi,?_⟩
      rw [h,ite_eq_right (nlt (leP _ _)),offset_eq]
      apply M.ext; intro x; rw [inserted,w]
      exact ⟨fun a => a.elim And.right (fun t => t.symm ▸ p),
        fun a => ((eq x).mp (u x a)).imp_left (fun b => ⟨b,a⟩)⟩
    · refine ⟨i,tll hi (leP _ _),?_⟩
      rw [h,ite_eq_left hi]
      apply M.ext; intro x; rw [w]
      exact ⟨And.right,fun a => ⟨((eq x).mp (u x a)).resolve_right (fun t => p (t ▸ a)),a⟩⟩
  · rintro ⟨i,hi,rfl⟩
    rw [h]
    rcases split_sum _ _ _ hi with t|⟨j,t,rfl⟩
    · rw [ite_eq_left t]
      have v := (M.power_spec _ _).mp ((k _).mpr ⟨i,t,rfl⟩)
      exact fun x hx => (eq x).mpr (.inl (v x hx))
    rw [ite_eq_right (nlt (leP _ _)),offset_eq]
    have v := (M.power_spec _ _).mp ((k _).mpr ⟨j,t,rfl⟩)
    exact fun x hx => (eq x).mpr (((inserted _ _ _ _).mp hx).imp_left (v x))

theorem no_compress {B C : M.obj} (f : FiniteIn M B) (p : M.sub C B)
    (miss : ∃ z, M.mem z B ∧ ¬ M.mem z C)
    (R : M.obj → M.obj → Prop) (d : D (base M).up (fun a => R a.1 a.2))
    (onto : ∀ z, M.mem z B → ∃ y, M.mem y C ∧ R y z)
    (uniq : ∀ y z t, M.mem y C → R y z → R y t → z=t) : False := by
  obtain ⟨w,hw,nw⟩ := miss
  let g := fun y => pick w (fun z => M.mem z B ∧ R y z)
  have v : V (base M) g := V.pick (r:=fun y z => M.mem z B ∧ R y z)
    (V.const _) (((V.last _).mem (V.const _)).and d)
  have eq (z) : M.mem z B ↔ ∃ y, M.mem y C ∧ z=g y := by
    constructor
    · intro h
      obtain ⟨y,hy,r⟩ := onto _ h
      exact ⟨y,hy,(pick_spec (p:=fun t => M.mem t B ∧ R y t) ⟨h,r⟩
        (fun t b => uniq _ _ _ hy b.2 r)).symm⟩
    · rintro ⟨y,_,rfl⟩
      rcases (pick_iff w (fun t => M.mem t B ∧ R y t) (g y)).mp rfl with a|a
      · exact a.1.1
      · rw [a.1]; exact hw
  have bound {U V : M.obj} (u : FiniteIn M U) (b : FiniteIn M V)
      {l : M.obj → M.obj} (a : IU823FO.V (base M) l)
      (e : ∀ z, M.mem z V ↔ ∃ y, M.mem y U ∧ z=l y) : card M V ≤ card M U := by
    obtain ⟨t,q⟩ := (card_spec u).1
    obtain ⟨s,k⟩ := seq_exists M (f:=fun i => read M (array M U l) (read M t i.v)) (by fo)
    apply (total _ _).resolve_right
    intro lt
    apply (card_spec b).2 _ lt
    refine ⟨s,fun z => (e z).trans ?_⟩
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨i,hi,rfl⟩ := (q _).mp hy
      exact ⟨i,hi,(k _).trans (array_read (array_spec a) hy)⟩
    · rintro ⟨i,hi,rfl⟩
      have hy := (q _).mpr ⟨i,hi,rfl⟩
      exact ⟨_,hy,(k _).trans (array_read (array_spec a) hy)⟩
  have c := fin_sub f p
  obtain ⟨y,hy,_⟩ := onto w hw
  have rev := bound f c (l:=fun z => if M.mem z C then z else y) (by fu)
    (fun z => ⟨fun h => ⟨z,p z h,(ite_eq_left h).symm⟩,by rintro ⟨_,_,rfl⟩; split <;> assumption⟩)
  exact nw ((same_size_sub c f (anti rev (bound c f v eq)) p).symm ▸ hw)

def ix (M : Model.{u}) (g : M.obj) (j i : N M) := val M g (cp j i)

def live (M : Model.{u}) (A L U : M.obj) (n j : N M) :=
  M.mem j.v A ∧ val M L j ≤ n ∧ ∀ t, t < val M L j → ix M U j t < n

def distinct (M : Model.{u}) (A L U : M.obj) :=
  ∀ j : N M, M.mem j.v A → ∀ i t, i < val M L j → t < val M L j →
    ix M U j i = ix M U j t → i=t

def sw (a b x : N M) := if x=a then b else if x=b then a else x

theorem sw2 (a b x : N M) : sw a b (sw a b x)=x := by
  unfold sw
  by_cases u : x=a <;> by_cases v : x=b <;> by_cases w : a=b <;>
    simp_all

theorem shuffle_sites {A L U : M.obj} (u : distinct M A L U) (n : N M) :
    ∃ g, ∀ j, live M A L U n j →
      (∀ i, i < val M L j → ix M g j i=ix M U j i) ∧
      ∀ t, t<n → ∃ i, i<n ∧ ix M g j i=t := by
  let Good := fun k : N M => ∃ g, ∀ j, live M A L U n j →
    (∀ i, i<k → i<val M L j → ix M g j i=ix M U j i) ∧
    (∀ i, i<n → ix M g j i<n) ∧
    (∀ i t, i<n → t<n → ix M g j i=ix M g j t → i=t) ∧
    ∀ t, t<n → ∃ i, i<n ∧ ix M g j i=t
  have d : D (base M) (fun z => Good (asN M z)) := by unfold Good live ix; fu
  have b : Good 0 := by
    obtain ⟨g,hg⟩ := graph_exists (t:=hi (M:=M)) (by fu)
    refine ⟨g,fun j _ => ?_⟩
    simp only [ix,hg.fun_eq,hi_cp]
    exact ⟨fun i h => (lt0 i h).elim,fun _ h => h,fun _ _ _ _ h => h,fun t h => ⟨t,h,rfl⟩⟩
  have step (k) (p : Good k) : Good (S k) := by
    obtain ⟨g,hg⟩ := p
    let f := fun j x => if k<val M L j then sw (ix M g j k) (ix M U j k) x else x
    obtain ⟨q,e⟩ := graph_exists (t:=fun v => f (lo v) (ix M g (lo v) (hi v)))
      (by unfold f sw ix; fu)
    refine ⟨q,fun j hj => ?_⟩
    obtain ⟨c,r,inj,a⟩ := hg j hj
    have z (i) : ix M q j i = f j (ix M g j i) := by rw [ix,e.fun_eq]; simp only [lo_cp,hi_cp]
    have v (x) : f j (f j x)=x := by unfold f; split; exact sw2 _ _ _; rfl
    have below (x) (h : x<n) : f j x < n := by
      unfold f sw
      split
      next y => split; exact hj.2.2 k y; split; exact r _ (tll y hj.2.1); exact h
      next => exact h
    simp only [z]
    refine ⟨?_,fun i h => below _ (r i h),?_,?_⟩
    · intro i hi t
      rcases ltS.mp hi with rfl|lt
      · simp [f,t,sw]
      rw [← c i lt t]
      unfold f sw
      split
      next y =>
        have n1 := tll y hj.2.1
        have ne := ne_of_lt lt
        rw [ite_eq_right (show ix M g j i ≠ ix M g j k from
          fun b => ne (inj _ _ (trans lt n1) n1 b)),c i lt t,
          ite_eq_right (show ix M U j i ≠ ix M U j k from fun b => ne (u j hj.1 _ _ t y b))]
      next => rfl
    · intro i t hi ht w
      exact inj _ _ hi ht ((v _).symm.trans ((congrArg (f j) w).trans (v _)))
    · intro t ht
      obtain ⟨i,hi,he⟩ := a _ (below _ ht)
      exact ⟨i,hi,by rw [he,v]⟩
  obtain ⟨g,hg⟩ := D.ind (r:=Good) d b step n
  exact ⟨g,fun j h => ⟨fun i v => (hg j h).1 i (tll v h.2.1) v,(hg j h).2.2.2⟩⟩

def fits (M : Model.{u}) (L U X z : M.obj) (j : N M) :=
  ∀ i, i<val M L j → (M.mem (ix M U j i).v z ↔ M.mem i.v (read M X j.v))

def safe (M : Model.{u}) (A L U X z : M.obj) (n : N M) :=
  ∀ j, live M A L U n j → ¬ fits M L U X z j

theorem ord_sub (n : N M) : M.sub n.v M.omega := by
  apply D.ind (r:=fun i => M.sub i.v M.omega) _ _ _ n
  · unfold Sets.sub; fo
  · exact fun z hz => (M.empty_spec _ hz).elim
  intro i h z hz
  exact ((inserted M i.v i.v z).mp hz).elim (h z) (fun e => e.symm ▸ i.ok)

theorem branch (p q r : Prop) [Decidable p] :
    (if p then q else r) ↔ (p ∧ q) ∨ (¬p ∧ r) := by split <;> simp_all

theorem avoid_fin {A L W U : M.obj} (b : Budget M A L W 1)
    (u : distinct M A L U) (X : M.obj) (n : N M) :
    ∃ z, safe M A L U X z n := by
  by_cases hn : 0<n
  · obtain ⟨g,p⟩ := shuffle_sites u n
    obtain ⟨C,c⟩ := sep (M.power n.v) (p:=fun z => ¬M.mem (0 : N M).v z) (by fo)
    let R := fun y z => M.sub z n.v ∧ ∃ j, live M A L U n j ∧ fits M L U X z j ∧
      ∀ i, i<n → (M.mem i.v y ↔ if i<val M L j then M.mem i.v (read M W j.v)
        else M.mem (ix M g j i).v z)
    have d : D (base M).up (fun t => R t.1 t.2) := by
      unfold R Sets.sub live fits ix
      simp only [branch]
      fu
    apply byContradiction
    intro no
    have full (z) : ∃ j, live M A L U n j ∧ fits M L U X z j :=
      byContradiction fun h => no ⟨z,fun j hj w => h ⟨j,hj,w⟩⟩
    apply no_compress (prefix_finite n) (fun z h => ((c z).mp h).1)
      ⟨n.v,(M.power_spec _ _).mpr (fun _ t => t),fun q => ((c _).mp q).2 hn⟩ R d
    · intro z hz
      obtain ⟨j,hj,t⟩ := full z
      obtain ⟨y,e⟩ := sep n.v (p:=fun x => if asN M x<val M L j then M.mem x (read M W j.v)
        else M.mem (ix M g j (asN M x)).v z)
        (by unfold ix; simp only [branch]; fu)
      have m (i) (hi : i<n) : M.mem i.v y ↔ if i<val M L j then M.mem i.v (read M W j.v)
          else M.mem (ix M g j i).v z := by rw [e,asN_v,and_iff_right (show M.mem i.v n.v from hi)]
      refine ⟨y,(c y).mpr ⟨(M.power_spec _ _).mpr (fun _ v => ((e _).mp v).1),?_⟩,
        (M.power_spec _ _).mp hz,j,hj,t,m⟩
      rw [m 0 hn,ite_eq_left (Sle.mp (b.1 j hj.1).1)]
      exact (b.1 j hj.1).2 _ (next _)
    · rintro y z v _ ⟨hz,j,hj,t,e⟩ ⟨hv,l,hl,r,q⟩
      have same (i) (a : i<val M L j) (a' : i<val M L l) :
          M.mem i.v (read M W j.v) ↔ M.mem i.v (read M W l.v) := by
        have m := (e i (tll a hj.2.1)).symm.trans (q i (tll a hj.2.1))
        rwa [ite_eq_left a,ite_eq_left a'] at m
      have eq : j=l := by
        rcases total j l with (s|s)|s
        · exact s
        · obtain ⟨i,a,a',ne⟩ := b.2 _ _ hj.1 hl.1 s
          exact (ne (same i a a')).elim
        · obtain ⟨i,a,a',ne⟩ := b.2 _ _ hl.1 hj.1 s
          exact (ne (same i a' a).symm).elim
      subst l
      apply M.ext
      intro x
      by_cases h : M.mem x n.v
      · let i : N M := ⟨x,ord_sub _ x h⟩
        obtain ⟨w,hw,eq⟩ := (p _ hj).2 i h
        change M.mem i.v z ↔ M.mem i.v v
        rw [← eq]
        rcases split_lt w (val M L j) with a|a
        · rw [(p _ hj).1 w a]
          exact (t _ a).trans (r _ a).symm
        have m := (e w hw).symm.trans (q w hw)
        rwa [ite_eq_right (nlt a),ite_eq_right (nlt a)] at m
      exact iff_of_false (fun t => h (hz x t)) (fun t => h (hv x t))
  · exact ⟨M.empty,fun _ h => (hn (tll (Sle.mp (b.1 _ h.1).1) h.2.1)).elim⟩

def agree (M : Model.{u}) (x y : M.obj) (n : N M) :=
  ∀ t, t<n → (M.mem t.v x ↔ M.mem t.v y)
def room (M : Model.{u}) (A L U X x : M.obj) (n : N M) :=
  ∀ m, ∃ y, safe M A L U X y m ∧ agree M x y n
def left (M : Model.{u}) (A L U X x : M.obj) (i : N M) :=
  ∀ m, ∃ y, safe M A L U X y m ∧ agree M x y i ∧ ¬M.mem i.v y
def greedy (M : Model.{u}) (A L U X x : M.obj) (n : N M) :=
  ∀ i, i<n → M.mem i.v x → ¬left M A L U X x i

theorem avoid_all {A L W U : M.obj} (b : Budget M A L W 1)
    (u : distinct M A L U) (X : M.obj) :
    ∃ z, ∀ j : N M, M.mem j.v A → ¬ fits M L U X z j := by
  have mono {y : M.obj} {m n : N M} (e : m ≤ n) (s : safe M A L U X y n) :
      safe M A L U X y m :=
    fun j h => s j ⟨h.1,ll h.2.1 e,fun i hi => tll (h.2.2 _ hi) e⟩
  have leq {x y i} (h : agree M x y i) (v : left M A L U X y i) :
      left M A L U X x i := by
    intro m
    obtain ⟨z,s,r,k⟩ := v m
    exact ⟨z,s,fun t ht => (h t ht).trans (r t ht),k⟩
  have existsG (n : N M) : ∃ x, room M A L U X x n ∧ greedy M A L U X x n := by
    apply D.ind (r:=fun n => ∃ x, room M A L U X x n ∧ greedy M A L U X x n) _ _ _ n
    · unfold greedy left room safe live fits agree ix; fu
    · refine ⟨M.empty,fun m => ?_,fun _ h => (lt0 _ h).elim⟩
      obtain ⟨x,h⟩ := avoid_fin b u X m
      exact ⟨x,h,fun _ p => (lt0 _ p).elim⟩
    rintro i ⟨x,v,g⟩
    have ext : ∃ z, agree M x z i ∧ room M A L U X z (S i) ∧
        (M.mem i.v z → ¬left M A L U X x i) := by
      by_cases h : left M A L U X x i
      · obtain ⟨z,_,a,r⟩ := h 0
        refine ⟨z,a,fun m => ?_,fun q => (r q).elim⟩
        obtain ⟨y,s,c,d⟩ := h m
        refine ⟨y,s,fun t ht => ?_⟩
        rcases ltS.mp ht with rfl|p
        · exact iff_of_false r d
        · exact (a t p).symm.trans (c t p)
      have pos : ∃ m, ∀ y, safe M A L U X y m → agree M x y i → M.mem i.v y := by
        apply byContradiction; intro ne
        apply h; intro m
        exact byContradiction fun e => ne ⟨m,fun y s r => byContradiction fun d => e ⟨y,s,r,d⟩⟩
      obtain ⟨m,p⟩ := pos
      obtain ⟨z,a,r⟩ := v m
      refine ⟨z,r,fun l => ?_,fun _ => h⟩
      obtain ⟨y,s,c⟩ := v (plus m l)
      refine ⟨y,mono (leQ _ _) s,fun t ht => ?_⟩
      rcases ltS.mp ht with rfl|q
      · exact iff_of_true (p z a r) (p y (mono (leP _ _) s) c)
      · exact (r t q).symm.trans (c t q)
    obtain ⟨z,a,r,e⟩ := ext
    refine ⟨z,r,fun t ht ybit h => ?_⟩
    rcases ltS.mp ht with rfl|q
    · exact e ybit (leq a h)
    · exact g t q ((a _ q).mpr ybit) (leq (fun j hj => a j (trans hj q)) h)
  have unique {x y n} (xg : greedy M A L U X x n) (yg : greedy M A L U X y n)
      (xr : room M A L U X x n) (yr : room M A L U X y n) : agree M x y n := by
    intro i hi
    apply byContradiction
    intro ne
    obtain ⟨j,⟨hj,d⟩,h⟩ := Machine.least
      (P:=fun t => t<n ∧ ¬(M.mem t.v x ↔ M.mem t.v y)) (by fo) ⟨i,hi,ne⟩
    have a : agree M x y j := fun t ht => byContradiction fun e => h _ ht ⟨trans ht hj,e⟩
    apply d
    constructor
    · intro q
      apply byContradiction; intro v
      apply xg j hj q; intro m
      obtain ⟨z,r,e⟩ := yr m
      exact ⟨z,r,fun t ht => (a t ht).trans (e t (trans ht hj)),fun w => v ((e j hj).mpr w)⟩
    · intro q
      apply byContradiction; intro v
      apply yg j hj q; intro m
      obtain ⟨z,r,e⟩ := xr m
      exact ⟨z,r,fun t ht => (a t ht).symm.trans (e t (trans ht hj)),fun w => v ((e j hj).mpr w)⟩
  obtain ⟨z,c⟩ := sep M.omega (p:=fun t => ∃ x, room M A L U X x (S (asN M t)) ∧
    greedy M A L U X x (S (asN M t)) ∧ M.mem t x)
    (by unfold greedy left room safe live fits agree ix; fu)
  have rz (n) : room M A L U X z n := by
    obtain ⟨x,r,g⟩ := existsG n
    have eq : agree M z x n := by
      intro i hi
      have rx : room M A L U X x (S i) := by
        intro m
        obtain ⟨y,s,a⟩ := r m
        exact ⟨y,s,fun t ht => a _ (tll ht (Sle.mpr hi))⟩
      have gx : greedy M A L U X x (S i) := fun t ht => g _ (tll ht (Sle.mpr hi))
      rw [c,asN_v,and_iff_right i.ok]
      exact ⟨fun ⟨_,u,v,q⟩ => (unique v gx u rx i (next _)).mp q,fun q => ⟨x,rx,gx,q⟩⟩
    intro m
    obtain ⟨y,t,a⟩ := r m
    exact ⟨y,t,fun j hj => (eq _ hj).trans (a _ hj)⟩
  refine ⟨z,fun j hj hit => ?_⟩
  have bounded (k : N M) : ∃ n, k ≤ n ∧ ∀ i, i<k → ix M U j i<n := by
    apply D.ind (r:=fun k => ∃ n, k ≤ n ∧ ∀ i, i<k → ix M U j i<n) _ _ _ k
    · unfold ix; fu
    · exact ⟨0,zle _,fun _ p => (lt0 _ p).elim⟩
    rintro t ⟨m,p,q⟩
    refine ⟨S (plus m (ix M U j t)),monoS (ll p (leP _ _)),fun i hi => ?_⟩
    rcases ltS.mp hi with rfl|a
    · exact ltS.mpr (leQ _ _)
    · exact ltS.mpr (ll (le_of_lt (q _ a)) (leP _ _))
  obtain ⟨n,t,e⟩ := bounded (val M L j)
  obtain ⟨y,s,a⟩ := rz n n
  exact s j ⟨hj,t,e⟩ (fun i hi => (a _ (e _ hi)).symm.trans (hit i hi))

theorem full_product {I : M.obj} (c : CountableIn M I) :
    Positive M I (fun _ => True) := by
  obtain ⟨e,ok,inj⟩ := c
  intro h
  obtain ⟨A,L,W,U,T,X,b,q,v⟩ := h 1
  let addr := fun i j => cp (asN M (read M e i)) j
  obtain ⟨g,d⟩ := graph_exists (t:=fun i => addr (read M U i.v) (val M T i))
    (by unfold addr; fo2; fu)
  have dist : distinct M A L g := by
    intro j hj i t hi ht eq
    have z := q j hj
    unfold ix at eq
    rw [d.fun_eq] at eq
    obtain ⟨a,k⟩ := cp_inj eq
    apply z.2 _ _ hi ht _ k
    apply inj _ _ (z.1 _ hi) (z.1 _ ht)
    simpa only [asN,ok _ (z.1 _ hi),ok _ (z.1 _ ht),dite_eq_left] using congrArg N.v a
  obtain ⟨z,hz⟩ := avoid_all b dist X
  let bits := fun i j => if M.mem (addr i j).v z then (1 : N M) else 0
  have r : RV (base M) (fun i => tape (bits i)) := by
    apply FnV.tape; unfold FnV bits addr; fu
  obtain ⟨j,hj,y⟩ := v _ (rows_rowsOf r) trivial
  apply hz _ hj
  intro i hi
  let w := read M U (cp j i).v
  have a := y i hi
  rw [row_rowsOf r ((q j hj).1 i hi),row,view] at a
  rw [(graph_exists (t:=bits w) (by unfold bits addr; fu)).bit_tape,
    (graph_exists (t:=fun n : N M => if M.mem n.v (read M X j.v) then (1 : N M) else 0)
      (by fu)).bit_tape] at a
  rw [ix,d.fun_eq]
  unfold bits at a
  by_cases p : M.mem (addr w (val M T (cp j i))).v z <;>
    by_cases t : M.mem i.v (read M X j.v) <;> simp [w] at p <;> simp [w,p,t,nz,Ne.symm nz] at a ⊢

theorem null_union_of_ad (ad : AD M) {I J : M.obj} (c : CountableIn M I)
    (k : CountableIn M J) (P : M.obj → M.obj → Prop)
    (d : D (base M).up (fun t => P t.1 t.2)) (h : ∀ j, M.mem j J → Null M I (P j)) :
    Null M I (fun r => ∃ j, M.mem j J ∧ P j r) := by
  have a := simultaneous_of_ad ad c k (fun j r => ¬ P j r) d.neg
    (fun j hj => (h j hj).subset (fun _ _ p => byContradiction p))
  exact Null.subset a (fun _ _ ⟨j,hj,p⟩ q => q _ hj p)

end IU222FO
