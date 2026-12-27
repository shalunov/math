import IU4101ProductRows
import IU4101Result

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift Classical
open IU4101TargetRows IU4101DenseMixed InvariantsUniversality.Chapter6.InternalJ
noncomputable section
namespace IU4101Dictionary
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 6000000
set_option maxRecDepth 7500

local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem tab_same {p q : Fn M} (hp : Inside p) (hq : Inside q)
    (n : N M) (h : ∀ i : N M, i < n → p i = q i) : tab n p = tab n q := by
  apply D.ind (r:=fun n => (∀ i : N M, i < n → p i = q i) → tab n p = tab n q) _ _ _ n h
  · let n := Num.norm (V.root M).up
    let i := Num.norm (V.last (base M))
    let k := Num.norm (V.root M)
    exact (D.allN ((i.lt n).imp (((FnV.fixed hp).call i).eq ((FnV.fixed hq).call i)))).imp
      ((k.tab (FnV.fixed hp)).eq (k.tab (FnV.fixed hq)))
  · intro _
    have step {p : Fn M} (h : Inside p) : Step (M:=M) (fun i w => cp (p i) w) :=
      fun d e => ((FnV.fixed h).call d).cp e
    unfold tab stack
    rw [iter_zero _ (step hp),iter_zero _ (step hq)]
  · intro k ih g
    have a : tab k p = tab k q := ih (fun i hi => g i (IU823FO.trans hi (next k)))
    have b : stack p k = stack q k := by
      have v := congrArg IU823FO.hi a
      simpa only [tab,hi_cp] using v
    unfold tab
    rw [stack_s hp,stack_s hq,b,g k (next k)]

def normalize (w : N M) := tab (lo w) (fun i => IU823FO.bool (look w i))
def Canonical (w : N M) := normalize w = w
def node (x : Real M) (n : N M) := tab n (bit x)

private theorem bitWord_inside (w : N M) : Inside (fun i => IU823FO.bool (look w i)) :=
  graph_exists (((Num.const w).look (Num.norm (V.root M))).bool)

theorem canonical_code {w : Γ → N M} (dw : Num A w) : D A (fun t => Canonical (w t)) := by
  unfold Canonical normalize
  let i := Num.norm (V.last A)
  exact (dw.lo.tab (show FnV A (fun a j => IU823FO.bool (look (w a) j)) from (dw.up.look i).bool)).eq dw

theorem canonical_of_node (x : Real M) (n : N M) : Canonical (node x n) := by
  unfold Canonical normalize node
  rw [lo_tab]
  apply tab_same (bitWord_inside _) (bitIn x)
  intro j hj
  rw [look_tab (bitIn x) hj,bit_bool]

theorem node_fits (x : Real M) (n : N M) : Fits x (node x n) := by
  change ∀ i, i < lo (tab n (bit x)) → bit x i = IU823FO.bool (look (tab n (bit x)) i)
  rw [lo_tab]
  intro j hj
  rw [look_tab (bitIn x) hj,bit_bool]

theorem canonical_equal {u v : N M} (hu : Canonical u) (hv : Canonical v) (l : lo u = lo v)
    (q : ∀ i : N M, i < lo u → IU823FO.bool (look u i) = IU823FO.bool (look v i)) :
    u = v := by
  rw [←hu,←hv]
  unfold normalize
  rw [←l]
  exact tab_same (bitWord_inside u) (bitWord_inside v) _ q

def Level (n w : N M) := Canonical w ∧ lo w = n

def Clash (u v : N M) :=
  ¬ Canonical u ∨ ¬ Canonical v ∨
    ∃ i : N M, i < lo u ∧ i < lo v ∧ IU823FO.bool (look u i) ≠ IU823FO.bool (look v i)

theorem level_code {n w : Γ → N M} (dn : Num A n) (dw : Num A w) :
    D A (fun t => Level (n t) (w t)) :=
  (canonical_code dw).and (dw.lo.eq dn)

theorem clash_code {u v : Γ → N M} (du : Num A u) (dv : Num A v) :
    D A (fun t => Clash (u t) (v t)) := by
  unfold Clash
  refine (canonical_code du).neg.or ((canonical_code dv).neg.or ?_)
  apply D.exN
  let i := Num.norm (V.last A)
  exact (i.lt du.up.lo).and ((i.lt dv.up.lo).and
    (((du.up.look i).bool).eq ((dv.up.look i).bool)).neg)

theorem actual_matrix (rel : N M → N M → Prop)
    (definable : ∀ {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}, Num A i → Num A j →
      D A (fun t => rel (i t) (j t))) :
    ∃ E, IU4101.Matrix M.omega E ∧
      ∀ i j : N M, IU4102.val E i.v j.v ↔ rel i j := by
  let prop := fun p : M.obj => ∃ i j : N M, p = M.ordered i.v j.v ∧ rel i j
  have d : D (base M) prop := by
    apply D.exN
    apply D.exN
    let i := Num.norm (V.last (base M)).up
    let j := Num.norm (V.last (base M).up)
    exact ((V.root M).up.up.eq (i.v.ord j.v)).and (definable i j)
  obtain ⟨E,hE⟩ := sep (M.power (M.power M.omega)) d
  refine ⟨E,?_,fun i j => ?_⟩
  · intro p hp
    obtain ⟨_,i,j,e,_⟩ := (hE p).mp hp
    exact ⟨i.v,j.v,i.ok,j.ok,(pair_iff _ _ _).mpr e⟩
  · rw [val_iff]
    change M.mem (M.ordered i.v j.v) E ↔ _
    rw [hE]
    constructor
    · rintro ⟨_,i',j',e,h⟩
      obtain ⟨iEq,jEq⟩ := op_inj e
      rwa [←N.ext iEq,←N.ext jEq] at h
    · intro h
      refine ⟨?_,i,j,rfl,h⟩
      apply (M.power_spec _ _).mpr
      intro z hz
      apply (M.power_spec _ _).mpr
      intro t ht
      rcases (M.pair_spec _ _ _).mp hz with rfl|rfl
      · rcases (M.pair_spec _ _ _).mp ht with rfl|rfl <;> exact i.ok
      · rcases (M.pair_spec _ _ _).mp ht with rfl|rfl
        · exact i.ok
        · exact j.ok

theorem actual_dictionary_matrices (M : Model.{u}) :
    ∃ D E, IU4101.Matrix M.omega D ∧ IU4101.Matrix M.omega E ∧
      (∀ n w : N M, IU4102.val D n.v w.v ↔ Level n w) ∧
      ∀ u v : N M, IU4102.val E u.v v.v ↔ Clash u v := by
  obtain ⟨D,g,d⟩ := actual_matrix Level level_code
  obtain ⟨E,h,e⟩ := actual_matrix Clash clash_code
  exact ⟨D,E,g,h,d,e⟩

def Admissible (r : M.obj) :=
  (∀ n : N M, ∃ w : N M, Level n w ∧ M.mem w.v r) ∧
    ∀ u v : N M, Clash u v → M.mem u.v r → M.mem v.v r → False

theorem admits_iff {D E r : M.obj}
    (dl : ∀ n w : N M, IU4102.val D n.v w.v ↔ Level n w)
    (cl : ∀ u v : N M, IU4102.val E u.v v.v ↔ Clash u v) :
    IU4101.Admits M.omega D E (IU4102.el r) ↔ Admissible r := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun n => ?_,fun u v e hu hv => b u.v v.v u.ok v.ok ((cl u v).mpr e) hu hv⟩
    obtain ⟨w,hw,ew,m⟩ := a n.v n.ok
    let j : N M := ⟨w,hw⟩
    exact ⟨j,(dl n j).mp ew,m⟩
  · rintro ⟨a,b⟩
    refine ⟨fun n hn => ?_,fun u v hu hv e um vm => ?_⟩
    · obtain ⟨w,e,m⟩ := a ⟨n,hn⟩
      exact ⟨w.v,w.ok,(dl ⟨n,hn⟩ w).mpr e,m⟩
    · let u' : N M := ⟨u,hu⟩
      let v' : N M := ⟨v,hv⟩
      exact b u' v' ((cl u' v').mp e) um vm

def chosenWord (r : M.obj) (n : N M) :=
  pick 0 (fun w : N M => Level n w ∧ M.mem w.v r)

private theorem chosen_code {r : Γ → M.obj} (dr : V A r) {n : Γ → N M} (dn : Num A n) :
    Num A (fun a => chosenWord (r a) (n a)) :=
  Num.pick (r:=fun a w => Level (n a) w ∧ M.mem w.v (r a))
    ((level_code dn.up (Num.norm (V.last A))).and ((Num.norm (V.last A)).v.mem dr.up))

theorem chosen_spec {r : M.obj} (h : Admissible r) (n : N M) :
    Level n (chosenWord r n) ∧ M.mem (chosenWord r n).v r := by
  obtain ⟨w,hw,hm⟩ := h.1 n
  have e : chosenWord r n = w := pick_spec ⟨hw,hm⟩ (fun v hv => by
    apply canonical_equal hv.1.1 hw.1 (hv.1.2.trans hw.2.symm)
    intro i hi
    apply Classical.byContradiction
    intro q
    exact h.2 v w (.inr (.inr ⟨i,hi,by rwa [hw.2,←hv.1.2],q⟩)) hv.2 hm)
  rw [e]
  exact ⟨hw,hm⟩

def realizing (r : M.obj) :=
  tape (fun i => IU823FO.bool (look (chosenWord r (S i)) i))

private theorem bool_invol (n : N M) : IU823FO.bool (IU823FO.bool n) = IU823FO.bool n := by
  unfold IU823FO.bool
  split <;> simp [nz]

theorem realizing_bit (r : M.obj) (i : N M) :
    bit (realizing r) i = IU823FO.bool (look (chosenWord r (S i)) i) := by
  let j := Num.norm (V.root M)
  have h : Inside (fun i => IU823FO.bool (look (chosenWord r (S i)) i)) :=
    graph_exists (((chosen_code (V.const r) j.s).look j).bool)
  unfold realizing
  rw [h.bit_tape,bool_invol]


theorem selected_fits (r : M.obj) (h : Admissible r) (w : N M) (wr : M.mem w.v r) :
    Canonical w ∧ Fits (realizing r) w := by
  refine ⟨Classical.byContradiction (fun n => h.2 w w (.inl n) wr wr),fun i hi => ?_⟩
  rw [realizing_bit]
  obtain ⟨lv,vr⟩ := chosen_spec h (S i)
  apply Classical.byContradiction
  intro q
  exact h.2 _ w (.inr (.inr ⟨i,lv.2.symm ▸ next i,hi,q⟩)) vr wr

/-- Exactly the truth set, not merely one selected prefix at each level.
    Noncanonical aliases are excluded by the self-conflict edge. -/
theorem realized (r : M.obj) (h : Admissible r) (w : N M) :
    M.mem w.v r ↔ Canonical w ∧ Fits (realizing r) w := by
  refine ⟨selected_fits r h w,?_⟩
  rintro ⟨cw,fw⟩
  obtain ⟨v,lv,vr⟩ := h.1 (lo w)
  have e := canonical_equal cw lv.1 lv.2.symm (fun i hi =>
    (fw i hi).symm.trans ((selected_fits r h v vr).2 i (lv.2.symm ▸ hi)))
  exact e.symm ▸ vr


private def canonicalCell (Y f : M.obj) (w : N M) :=
  if Canonical w then chartCell Y f w else M.empty

private theorem canonical_cell_spec (Y f : M.obj) (w : N M) (x : M.obj) :
    M.mem x (canonicalCell Y f w) ↔ M.mem x Y ∧ Canonical w ∧ Fits (view M (read M f x)) w := by
  unfold canonicalCell
  by_cases h : Canonical w
  · simp [h,chartCell_spec]
  · simp [h,M.empty_spec]

private theorem canonical_cell_code (Y f : M.obj) {w : Γ → N M} (dw : Num A w) :
    V A (fun t => canonicalCell Y f (w t)) := by
  let r := fun a (x : M.obj) => (Canonical (w a) ∧ x = chartCell Y f (w a)) ∨
    (¬ Canonical (w a) ∧ x = M.empty)
  have h := (canonical_code dw).up
  exact V.spec (r:=r) ((h.and (chartCell_code Y f dw)).or (h.neg.and (V.const M.empty)))
    (fun a x => by unfold r canonicalCell; by_cases h : Canonical (w a) <;> simp [h])

theorem canonical_target_basis {Y f : M.obj}
    (g : IU4102.graph f (IU4102.el Y) (IU4102.el (cantor M)))
    (onto : ∀ z, M.mem z (cantor M) → ∃ x, IU4102.val f x z)
    (inj : ∀ x y z, IU4102.val f x z → IU4102.val f y z → x = y) :
    ∃ T, IU4101.Basic M.omega Y T ∧ Chart Y T (cantor M) f ∧
      ∀ w : N M, ∀ x, IU4102.row T w.v x ↔
        M.mem x Y ∧ Canonical w ∧ Fits (view M (read M f x)) w := by
  obtain ⟨T,gt,et⟩ := graph_exact M.omega (P:=fun U => IU4102.sub U Y)
    (canonical_cell_code Y f (Num.norm (V.root M)))
    (fun i _ x h => ((canonical_cell_spec Y f (asN M i) x).mp h).1)
  have r (w : N M) (x : M.obj) : IU4102.row T w.v x ↔
      M.mem x Y ∧ Canonical w ∧ Fits (view M (read M f x)) w := by
    unfold IU4102.row
    simp only [et,w.ok,true_and,asN_v,exists_eq_left]
    exact canonical_cell_spec Y f w x
  have rd {x : M.obj} {p : Real M} (h : IU4102.val f x p.v) :
      view M (read M f x) = p := (congrArg (view M) (read_old g h)).trans (view_eq p)
  refine ⟨T,⟨gt,?_,?_⟩,⟨g,onto,inj,fun _ h => h,?_,?_⟩,r⟩
  · intro x hx
    let p := view M (read M f x)
    exact ⟨(node p 0).v,(node p 0).ok,
      (r _ _).mpr ⟨hx,canonical_of_node p 0,node_fits p 0⟩⟩
  · intro x y hx hy e
    have xf := legal_read_old g hx
    have yf := legal_read_old g hy
    let p : Real M := ⟨_,(M.power_spec _ _).mp (IU4103.typed g xf).2⟩
    let q : Real M := ⟨_,(M.power_spec _ _).mp (IU4103.typed g yf).2⟩
    have k : p = q := Real.by_bit (fun i => by
      let w := node p (S i)
      have w₀ := node_fits p (S i)
      have xx := (r w x).mpr ⟨hx,canonical_of_node p (S i),(rd (p:=p) xf).symm ▸ w₀⟩
      have w₁ := rd (p:=q) yf ▸ ((r w y).mp ((e w.v w.ok).mp xx)).2.2
      have j : i < lo w := by unfold w node; rw [lo_tab]; exact next _
      exact (w₀ i j).trans (w₁ i j).symm)
    have v : read M f x = read M f y := congrArg Real.v k
    exact inj _ _ _ xf (by rwa [v])
  · intro x p w xp pw
    let u := node p (lo w)
    have uf := node_fits p (lo w)
    refine ⟨u,(r _ _).mpr ⟨(IU4103.typed g xp).1,canonical_of_node p (lo w),(rd xp).symm ▸ uf⟩,
      fun y q yq yT i iw => ?_⟩
    have qf := rd yq ▸ ((r _ _).mp yT).2.2
    have il : i < lo u := by unfold u node; rw [lo_tab]; exact iw
    exact (qf i il).trans ((uf i il).symm.trans (pw i iw))
  · intro x p i xp xi
    exact ⟨i,rd xp ▸ ((r _ _).mp xi).2.2,fun y q yq h =>
      (r _ _).mpr ⟨(IU4103.typed g yq).1,((r i x).mp xi).2.1,(rd yq).symm ▸ h⟩⟩

/-- No phantom branch admitted by the dictionary: every valid internal
    selection of canonical words reconstructs exactly a code row with
    precisely that complete truth set, and conversely. -/
theorem target_dictionary {Y f C c T D E : M.obj}
    (g : IU4102.graph f (IU4102.el Y) (IU4102.el (cantor M)))
    (onto : ∀ z, M.mem z (cantor M) → ∃ x, IU4102.val f x z)
    (yr : ∀ x, M.mem x Y ↔ IU4102.row C c x)
    (basis : ∀ w : N M, ∀ x, IU4102.row T w.v x ↔
      M.mem x Y ∧ Canonical w ∧ Fits (view M (read M f x)) w)
    (dl : ∀ n w : N M, IU4102.val D n.v w.v ↔ Level n w)
    (cl : ∀ u v : N M, IU4102.val E u.v v.v ↔ Clash u v) :
    IU4101.Dictionary M.omega D E C c T := by
  intro r _
  rw [admits_iff dl cl]
  constructor
  · intro h
    let p := realizing r
    obtain ⟨y,yf⟩ := onto p.v ((M.power_spec _ _).mpr p.sub)
    have yY : M.mem y Y := (IU4103.typed g yf).1
    refine ⟨y,(yr y).mp yY,fun k kw => ?_⟩
    let w : N M := ⟨k,kw⟩
    rw [basis w,read_old g yf,view_eq,and_iff_right yY]
    exact (realized r h w).symm
  · rintro ⟨y,yc,h⟩
    have yY := (yr y).mpr yc
    let p := view M (read M f y)
    have q (w : N M) : M.mem w.v r ↔ Canonical w ∧ Fits p w :=
      (h w.v w.ok).symm.trans ((basis w y).trans (and_iff_right yY))
    constructor
    · intro n
      exact ⟨node p n,⟨canonical_of_node p n,lo_tab _ _⟩,
        (q _).mpr ⟨canonical_of_node p n,node_fits p n⟩⟩
    · intro u v e U W
      obtain ⟨uc,uf⟩ := (q u).mp U
      obtain ⟨vc,vf⟩ := (q v).mp W
      rcases e with e|e|⟨i,hi,hj,e⟩
      · exact e uc
      · exact e vc
      · exact e ((uf i hi).symm.trans (vf i hj))

/-- Actual shared-form target matrices and exact chart dictionary on
    each original code row below the prescribed countable height. -/
theorem all_row_dictionaries (HZ : IU4102.ZF M.obj) {a L C E Q : M.obj}
    (oa : IU4102.ord a) (tw : IU4102.tower M.omega a L C E Q) (lad : IU4102.ladder M.omega a L)
    (slot : ∀ i, M.mem i a → IU4102.lim i → ∀ k, IU4102.Native.LadderDomain L i k ↔ M.mem k M.omega) :
    ∃ D F, IU4101.Matrix M.omega D ∧ IU4101.Matrix M.omega F ∧
      (∀ n w : N M, IU4102.val D n.v w.v ↔ Level n w) ∧
      (∀ u v : N M, IU4102.val F u.v v.v ↔ Clash u v) ∧
      ∀ c, M.mem c a → ∃ Y T g, (∀ y, M.mem y Y ↔ IU4102.row C c y) ∧
        IU4101.Basic M.omega Y T ∧ Chart Y T (cantor M) g ∧ IU4101.Dictionary M.omega D F C c T := by
  obtain ⟨D,F,md,mf,ed,ef⟩ := actual_dictionary_matrices M
  obtain ⟨W,_,maps⟩ := IU4101ProductRows.all_target_maps HZ oa tw lad slot
  refine ⟨D,F,md,mf,ed,ef,fun c ca => ?_⟩
  let Y := read M C c
  let g := read M W c
  have yr (x : M.obj) := IU4101ProductRows.row_read tw (.inl ca) x
  have w := maps c ca
  have gr : IU4102.graph g (IU4102.el Y) (IU4102.el (cantor M)) := by
    have e : IU4102.row C c = IU4102.el Y := funext fun x => propext (yr x).symm
    exact e ▸ w.graph
  obtain ⟨T,b,ch,fit⟩ := canonical_target_basis gr w.onto w.inj
  exact ⟨Y,T,g,yr,b,ch,target_dictionary gr w.onto yr fit ed ef⟩



/-- One actual physical source basis and one absolute-style arithmetic
    dictionary for every literal target row, with the SAME target basis
    used in both Dictionary and every actual local selector. -/
theorem all_local_with_dictionary (M : Model.{u}) (HZ : IU4102.ZF M.obj)
    (hw : IU4102.omega M.omega) (ad : IU4102.AD M.omega)
    {a X L C E Q : M.obj} (oa : IU4102.ord a) (na : ¬ IU4102.void a)
    (cnt : IU4102.emb (IU4102.el a) (IU4102.el M.omega))
    (raw : ∀ D, M.mem D X ↔ IU4102.Native.RawAddressData M.omega a D)
    (tw : IU4102.tower M.omega a L C E Q) (lad : IU4102.ladder M.omega a L)
    (slot : ∀ i, M.mem i a → IU4102.lim i → ∀ k, IU4102.Native.LadderDomain L i k ↔ M.mem k M.omega) :
    ∃ B D F, IU4101.Basic M.omega X B ∧ IU4101.Matrix M.omega D ∧ IU4101.Matrix M.omega F ∧
      (∀ n w : N M, IU4102.val D n.v w.v ↔ Level n w) ∧
      (∀ u v : N M, IU4102.val F u.v v.v ↔ Clash u v) ∧
      ∀ c, M.mem c a → ∃ Y T, (∀ y, M.mem y Y ↔ IU4102.row C c y) ∧
        IU4101.Basic M.omega Y T ∧ IU4101.Dictionary M.omega D F C c T ∧
        ∀ R, IU4101.FullRelation X C c R → IU4101.Selects M.omega X B C c T R := by
  obtain ⟨P,C',B,G,f,_,xp,r,src,dense⟩ :=
    IU4101PhysicalTopology.chart_of_physical_carrier M HZ hw ad oa na cnt raw
  have ba : IU4101.Basic M.omega X B := xp ▸ r.basic
  obtain ⟨D,F,md,mf,ed,ef,h⟩ := all_row_dictionaries HZ oa tw lad slot
  refine ⟨B,D,F,ba,md,mf,ed,ef,fun c ca => ?_⟩
  obtain ⟨Y,T,g,yr,bt,dst,d⟩ := h c ca
  exact ⟨Y,T,yr,bt,d,fun R h => selects_of_charts ad ba src dense dst yr h⟩



/-- Keep the original basis on the independent simultaneous canonizer
    and forced-fiber branch. Only the strictness/local selection branch
    uses the canonical signed neighborhood refinement. Both remain
    on the identical original tower and unaltered comparison R. -/
theorem threshold_split_bases (HZ : IU4102.ZF M.obj)
    {w a L C E Q X O R P p B : M.obj}
    (hw : IU4102.omega w) (tw : IU4102.tower w a L C E Q)
    (lad : IU4102.ladder w a L) (ha : IU4102.ord a)
    (geom : IU4103.PrefixGeometry Q a P) (lo : IU4101.Attained Q P a)
    (old : IU4101.Presentation w X O R a Q P p)
    (sim : IU4101.Simultaneous w X O R a)
    (newBasis : IU4101.Basic w X B) {charts : M.obj → M.obj → Prop}
    (lifts : IU4101.LocalLifts charts w X B R a C)
    (relative : IU4101.RelativeTests charts w a L X B R C E) :
    IU4101.Both w X O R a Q := by
  let refined : IU4101.Presentation w X B R a Q P p :=
    ⟨newBasis,old.ranks,old.quotient,old.surj,old.agree⟩
  refine ⟨?_,sim⟩
  intro b pb ba
  refine ⟨IU4101.thresholdExists HZ ha (IU4101.leOrd ha ba) pb,?_⟩
  intro t cut Z
  refine ⟨?_,IU4101.forcedFiber HZ hw tw lad ha geom lo old sim cut⟩
  intro every inc
  obtain ⟨d,td,db⟩ := cut.2.1
  exact (IU4101.strictRows_of_inputs HZ hw tw lad ha geom lo refined lifts relative ba db).2
    (IU4101.reverseFromTest HZ hw tw ha geom lo cut.1 td every inc)


end IU4101Dictionary
