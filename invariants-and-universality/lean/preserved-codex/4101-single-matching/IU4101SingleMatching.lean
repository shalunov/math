import IU4101Dictionary

open IU16410 IU823FO IU4101ADRecoding IU4101RawPayload Classical
noncomputable section
namespace IU4101SingleMatching
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 10000000
set_option maxRecDepth 8500

local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

/-- A coded internally finite list of matched vertex pairs. Each pair
    is two genuine internal numerical indices; duplicates are harmless. -/
def Meets (w i j : N M) := ∃ k : N M, k < lo w ∧ look w k = cp i j

theorem meets_code {w i j : Γ → N M} (dw : Num A w) (di : Num A i) (dj : Num A j) :
    D A (fun t => Meets (w t) (i t) (j t)) := by
  apply D.exN
  let k := Num.norm (V.last A)
  exact (k.lt dw.up.lo).and ((dw.up.look k).eq (di.up.cp dj.up))

theorem meets_mono {u v i j : N M} (p : Pre u v) :
    Meets u i j → Meets v i j := by
  rintro ⟨k,ku,r⟩
  exact ⟨k,tll ku p.1,(p.2 k ku).symm.trans r⟩

def Consistent (w : N M) :=
  ∀ i j k l : N M, Meets w i j → Meets w k l → (i = k ↔ j = l)

def pairVal (B : M.obj) (i j : N M) := IU4102.val B i.v j.v

theorem val_code {B : Γ → M.obj} {i j : Γ → N M}
    (dB : V A B) (di : Num A i) (dj : Num A j) :
    D A (fun t => pairVal (B t) (i t) (j t)) :=
  ((di.v.ord dj.v).mem dB).congr (fun _ => (val_iff _ _ _).symm)

/-- The actual label table and binary constraints (for example rank
    tags, rooted parent incidences and old matched pattern) are
    preserved already on finite matches. -/
def Legal (L E E' : M.obj) (w : N M) :=
  Consistent w ∧ (∀ i j, Meets w i j → pairVal L i j) ∧
    ∀ i j k l, Meets w i j → Meets w k l → (pairVal E i k ↔ pairVal E' j l)

theorem legal_code {L E E' : Γ → M.obj} (dL : V A L) (dE : V A E) (dE' : V A E')
    {w : Γ → N M} (dw : Num A w) :
    D A (fun t => Legal (L t) (E t) (E' t) (w t)) := by
  have four {R : Γ → N M → N M → N M → N M → Prop}
      (h : D A.up.up.up.up (fun t => R t.1.1.1.1
        (asN M t.1.1.1.2) (asN M t.1.1.2) (asN M t.1.2) (asN M t.2))) :
      D A (fun t => ∀ i j k l, R t i j k l) := D.allN (D.allN (D.allN (D.allN h)))
  have two {R : Γ → N M → N M → Prop}
      (h : D A.up.up (fun t => R t.1.1 (asN M t.1.2) (asN M t.2))) :
      D A (fun t => ∀ i j, R t i j) := D.allN (D.allN h)
  apply D.and
  · unfold Consistent
    apply four
    let i := (Num.norm (V.last A)).up.up.up
    let j := (Num.norm (V.last A.up)).up.up
    let k := (Num.norm (V.last A.up.up)).up
    let l := Num.norm (V.last A.up.up.up)
    let ww := dw.up.up.up.up
    exact (meets_code ww i j).imp ((meets_code ww k l).imp ((i.eq k).iff (j.eq l)))
  · apply D.and
    · apply two
      let i := (Num.norm (V.last A)).up
      let j := Num.norm (V.last A.up)
      exact (meets_code dw.up.up i j).imp (val_code dL.up.up i j)
    · apply four
      let i := (Num.norm (V.last A)).up.up.up
      let j := (Num.norm (V.last A.up)).up.up
      let k := (Num.norm (V.last A.up.up)).up
      let l := Num.norm (V.last A.up.up.up)
      let ww := dw.up.up.up.up
      exact (meets_code ww i j).imp ((meets_code ww k l).imp
        ((val_code dE.up.up.up.up i k).iff (val_code dE'.up.up.up.up j l)))

def Cover (w k : N M) := (∃ j, Meets w k j) ∧ ∃ i, Meets w i k

theorem cover_code {w k : Γ → N M} (dw : Num A w) (dk : Num A k) :
    D A (fun t => Cover (w t) (k t)) :=
  D.and (D.exN (r:=fun a j => Meets (w a) (k a) j)
    (meets_code dw.up dk.up (Num.norm (V.last A))))
    (D.exN (r:=fun a i => Meets (w a) i (k a))
      (meets_code dw.up (Num.norm (V.last A)) dk.up))

/-- This is a single local extension test: it asks only for a finite
    longer matching, coverage of one roster slot in each direction,
    and a verifiable certificate for the current dense-open request. -/
def Next (L E E' : M.obj) (Cert : N M → N M → Prop) (i w t : N M) :=
  Pre w t ∧ Legal L E E' t ∧ Cover t i ∧ Cert i t

variable {L E E' : M.obj} {Cert : N M → N M → Prop}

def Definable (Cert : N M → N M → Prop) :=
  ∀ {δ : Type u} {G : Ctx M δ} {i w : δ → N M}, Num G i → Num G w →
    D G (fun a => Cert (i a) (w a))

theorem next_code (cert : Definable Cert) {i w t : Γ → N M}
    (di : Num A i) (dw : Num A w) (dt : Num A t) :
    D A (fun a => Next L E E' Cert (i a) (w a) (t a)) :=
  (D.pre dw dt).and
    ((legal_code (V.const L) (V.const E) (V.const E') dt).and
      ((cover_code dt di).and (cert di dt)))

def chooseNext (L E E' : M.obj) (Cert : N M → N M → Prop) (i w : N M) :=
  pick 0 (fun t => TraceP.Least (Next L E E' Cert i w) t)

theorem choose_code (cert : Definable Cert) {i w : Γ → N M} (di : Num A i) (dw : Num A w) :
    Num A (fun a => chooseNext L E E' Cert (i a) (w a)) := by
  unfold chooseNext
  apply Num.pick
  unfold TraceP.Least
  let t := Num.norm (V.last A)
  apply D.and (next_code cert di.up dw.up t)
  apply D.allN
  let s := Num.norm (V.last A.up)
  exact (s.lt t.up).imp (next_code cert di.up.up dw.up.up s).neg

theorem chosen (cert : Definable Cert) (i w : N M)
    (e : ∃ t, Next L E E' Cert i w t) :
    Next L E E' Cert i w (chooseNext L E E' Cert i w) := by
  obtain ⟨k,t⟩ := TraceP.least_exists
    (next_code cert (Num.const i) (Num.const w) (Num.norm (V.root M))) e
  have eq : chooseNext L E E' Cert i w = k :=
    pick_spec (p:=TraceP.Least (Next L E E' Cert i w)) t
      (fun _ v => anti (TraceP.Least.le v t.1) (TraceP.Least.le t v.1))
  rw [eq]
  exact t.1

def chain (L E E' : M.obj) (Cert : N M → N M → Prop) (w : N M) :=
  iter w (chooseNext L E E' Cert)

theorem chain_inside (cert : Definable Cert) (w : N M) : Inside (chain L E E' Cert w) := by
  apply graph_exists
  exact Num.iter (s:=fun _ => chooseNext L E E' Cert) (Num.const w) (Num.norm (V.root M))
    (choose_code cert (Num.norm (V.last (base M))).up (Num.norm (V.last (base M).up)))

theorem chain_step (cert : Definable Cert) (start : N M)
    (ext : ∀ i w, Legal L E E' w → ∃ t, Next L E E' Cert i w t)
    (initial : Legal L E E' start) :
    ∀ i, Next L E E' Cert i (chain L E E' Cert start i) (chain L E E' Cert start (S i)) := by
  have step : Step (chooseNext L E E' Cert) := fun i w => choose_code cert i w
  have h : Inside (chain L E E' Cert start) := chain_inside cert start
  have law (i : N M) : Legal L E E' (chain L E E' Cert start i) := by
    apply D.ind (r:=fun i => Legal L E E' (chain L E E' Cert start i)) _ _ _ i
    · exact legal_code (V.const L) (V.const E) (V.const E')
        ((FnV.fixed h).call (Num.norm (V.root M)))
    · unfold chain
      rwa [iter_zero _ step]
    · intro n hn
      unfold chain
      rw [iter_succ _ step]
      exact (chosen cert _ _ (ext n _ hn)).2.1
  intro i
  unfold chain
  rw [iter_succ _ step]
  exact chosen cert _ _ (ext i _ (law i))

theorem chain_pre {f : Fn M} (hf : Inside f) (succ : ∀ i, Pre (f i) (f (S i)))
    {i j : N M} (ij : i ≤ j) : Pre (f i) (f j) := by
  apply D.ind (r:=fun j => i ≤ j → Pre (f i) (f j)) _ _ _ j ij
  · let j := Num.norm (V.root M)
    let ff := FnV.fixed (A:=base M) hf
    exact ((Num.const i).eq j |>.or ((Num.const i).lt j)).imp
      (D.pre (Num.const (f i)) (ff.call j))
  · rintro (rfl|l)
    · exact Pre.refl _
    · exact (lt0 _ l).elim
  · intro j ih p
    rcases p with rfl|l
    · exact Pre.refl _
    · exact (ih (ltS.mp l)).trans (succ j)

def UnionMatch (f : Fn M) (i j : N M) := ∃ n : N M, Meets (f (S n)) i j

theorem union_code {f : Γ → Fn M} (df : FnV A f) {i j : Γ → N M}
    (di : Num A i) (dj : Num A j) : D A (fun a => UnionMatch (f a) (i a) (j a)) := by
  apply D.exN
  exact meets_code (df.up.call (Num.norm (V.last A)).s) di.up dj.up

theorem union_constraints {f : Fn M} (hf : Inside f)
    (st : ∀ n, Next L E E' Cert n (f n) (f (S n))) :
    (∀ i, ∃ j, UnionMatch f i j) ∧ (∀ j, ∃ i, UnionMatch f i j) ∧
    (∀ i j, UnionMatch f i j → pairVal L i j) ∧
    ∀ i j k l, UnionMatch f i j → UnionMatch f k l →
      (i = k ↔ j = l) ∧ (pairVal E i k ↔ pairVal E' j l) := by
  have mono (n : N M) : Pre (f n) (f (S n)) := (st n).1
  have leg (n : N M) : Legal L E E' (f (S n)) := (st n).2.1
  refine ⟨fun i => ?_,fun j => ?_,fun i j h => ?_,fun i j k l h h' => ?_⟩
  · obtain ⟨j,e⟩ := (st i).2.2.1.1
    exact ⟨j,i,e⟩
  · obtain ⟨i,e⟩ := (st j).2.2.1.2
    exact ⟨i,j,e⟩
  · obtain ⟨n,e⟩ := h
    exact (leg n).2.1 i j e
  · obtain ⟨n,e⟩ := h
    obtain ⟨m,g⟩ := h'
    have joined (s : N M) (ns : S n ≤ S s) (ms : S m ≤ S s) :
        (i = k ↔ j = l) ∧ (pairVal E i k ↔ pairVal E' j l) := by
      have a := meets_mono (chain_pre hf mono ns) e
      have b := meets_mono (chain_pre hf mono ms) g
      exact ⟨(leg s).1 i j k l a b,(leg s).2.2 i j k l a b⟩
    rcases total (S n) (S m) with p|p
    · exact joined m p (IU823FO.refl _)
    · exact joined n (IU823FO.refl _) (le_of_lt p)

/-- Union of the least-extension recursion is one actual internal
    bijection on the numerical roster. It keeps the full label and
    incidence constraints and every finite dense certificate. -/
theorem actual_matching (cert : Definable Cert) (start : N M)
    (ext : ∀ i w, Legal L E E' w → ∃ t, Next L E E' Cert i w t)
    (initial : Legal L E E' start) :
    ∃ f : M.obj, IU4102.graph f (IU4102.el M.omega) (IU4102.el M.omega) ∧
      (∀ j, M.mem j M.omega → ∃ i, IU4102.val f i j) ∧
      (∀ i j k, IU4102.val f i k → IU4102.val f j k → i = j) ∧
      (∀ i j : N M, IU4102.val f i.v j.v ↔ UnionMatch (chain L E E' Cert start) i j) ∧
      (∀ i, Cert i (chain L E E' Cert start (S i))) ∧
      (∀ i j : N M, IU4102.val f i.v j.v → pairVal L i j) ∧
      ∀ i j k l : N M, IU4102.val f i.v j.v → IU4102.val f k.v l.v →
        (pairVal E i k ↔ pairVal E' j l) := by
  let h := chain L E E' Cert start
  have hf : Inside h := chain_inside cert start
  have st := chain_step cert start ext initial
  obtain ⟨a,b,labels,coh⟩ := union_constraints hf st
  obtain ⟨f,m,vf⟩ := IU4101Dictionary.actual_matrix (UnionMatch h)
    (fun {_ _ _ _} di dj => union_code (FnV.fixed hf) di dj)
  have type (i j : M.obj) (h : IU4102.val f i j) :
      M.mem i M.omega ∧ M.mem j M.omega := IU4101.matrixType m h
  have valFun (i : N M) : ∃ j : N M, ∀ k : M.obj, IU4102.val f i.v k ↔ k = j.v := by
    obtain ⟨j,hj⟩ := a i
    refine ⟨j,fun k => ⟨?_,fun e => e.symm ▸ (vf i j).mpr hj⟩⟩
    intro q
    let k' : N M := ⟨k,(type _ _ q).2⟩
    exact congrArg N.v ((coh i k' i j ((vf i k').mp q) hj).1.mp rfl)
  refine ⟨f,⟨m,fun i iw => ?_⟩,?_,?_,vf,fun i => (st i).2.2.2,?_,?_⟩
  · obtain ⟨j,v⟩ := valFun ⟨i,iw⟩
    exact ⟨j.v,v⟩
  · intro j jw
    let n : N M := ⟨j,jw⟩
    obtain ⟨i,hi⟩ := b n
    exact ⟨i.v,(vf i n).mpr hi⟩
  · intro i j k a b
    let x : N M := ⟨i,(type _ _ a).1⟩
    let y : N M := ⟨j,(type _ _ b).1⟩
    let z : N M := ⟨k,(type _ _ a).2⟩
    exact congrArg N.v ((coh x z y z ((vf _ _).mp a) ((vf _ _).mp b)).1.mpr rfl)
  · exact fun i j h => labels i j ((vf _ _).mp h)
  · exact fun i j k l h h' => (coh i j k l ((vf _ _).mp h) ((vf _ _).mp h')).2

def appendPair (w i j : N M) := tab (S (lo w)) (fun k =>
  if k < lo w then look w k else cp i j)

theorem append_code {w i j : Γ → N M} (dw : Num A w) (di : Num A i) (dj : Num A j) :
    Num A (fun a => appendPair (w a) (i a) (j a)) := by
  let k := Num.norm (V.last A)
  exact dw.lo.s.tab (show FnV A (fun a k => if k < lo (w a) then look (w a) k else cp (i a) (j a)) from
    Num.cond (k.lt dw.up.lo) (dw.up.look k) (di.up.cp dj.up))

private theorem append_inside (w i j : N M) :
    Inside (fun k => if k < lo w then look w k else cp i j) := by
  let k := Num.norm (V.root M)
  exact graph_exists (Num.cond (k.lt (Num.const (lo w))) ((Num.const w).look k) (Num.const (cp i j)))

theorem append_pre (w i j : N M) : Pre w (appendPair w i j) := by
  refine ⟨?_,fun k hk => ?_⟩
  · unfold appendPair
    rw [lo_tab]
    exact le_of_lt (next _)
  · unfold appendPair
    rw [look_tab (append_inside w i j) (IU823FO.trans hk (next _)),ite_eq_left hk]

theorem meets_append (w i j k l : N M) :
    Meets (appendPair w i j) k l ↔ Meets w k l ∨ k = i ∧ l = j := by
  constructor
  · rintro ⟨n,hn,e⟩
    have q : n < S (lo w) := by simpa only [appendPair,lo_tab] using hn
    have a := look_tab (append_inside w i j) q
    change look (appendPair w i j) n = _ at a
    rw [e] at a
    rcases ltS.mp q with rfl|less
    · rw [ite_eq_right (ir _)] at a
      exact .inr (cp_inj a)
    · rw [ite_eq_left less] at a
      exact .inl ⟨n,less,a.symm⟩
  · rintro (h|⟨rfl,rfl⟩)
    · exact meets_mono (append_pre _ _ _) h
    · refine ⟨lo w,?_,?_⟩
      · unfold appendPair
        rw [lo_tab]
        exact next _
      · unfold appendPair
        rw [look_tab (append_inside _ _ _) (next _),ite_eq_right (ir _)]

/-- A local finite list check for adding precisely one new match.
    Directions of each recorded binary constraint need not agree. -/
def Compatible (L E E' : M.obj) (w i j : N M) :=
  pairVal L i j ∧ (pairVal E i i ↔ pairVal E' j j) ∧
    ∀ k l, Meets w k l → (i = k ↔ j = l) ∧
      (pairVal E i k ↔ pairVal E' j l) ∧ (pairVal E k i ↔ pairVal E' l j)

theorem append_legal {w i j : N M} (law : Legal L E E' w) (h : Compatible L E E' w i j) :
    Legal L E E' (appendPair w i j) := by
  have checkPair (a b c d : N M)
      (x : Meets (appendPair w i j) a b) (y : Meets (appendPair w i j) c d) :
      (a = c ↔ b = d) ∧ (pairVal E a c ↔ pairVal E' b d) := by
    rcases (meets_append _ _ _ _ _).mp x with oldx|⟨rfl,rfl⟩ <;>
      rcases (meets_append _ _ _ _ _).mp y with oldy|⟨rfl,rfl⟩
    · exact ⟨law.1 _ _ _ _ oldx oldy,law.2.2 _ _ _ _ oldx oldy⟩
    · obtain ⟨same,_,edge⟩ := h.2.2 _ _ oldx
      exact ⟨⟨fun p => ((same.mp p.symm)).symm,fun p => ((same.mpr p.symm)).symm⟩,edge⟩
    · exact ⟨(h.2.2 _ _ oldy).1,(h.2.2 _ _ oldy).2.1⟩
    · exact ⟨⟨fun _ => rfl,fun _ => rfl⟩,h.2.1⟩
  refine ⟨fun a b c d x y => (checkPair a b c d x y).1,?_,fun a b c d x y => (checkPair a b c d x y).2⟩
  intro a b x
  rcases (meets_append _ _ _ _ _).mp x with x|⟨rfl,rfl⟩
  · exact law.2.1 _ _ x
  · exact h.1

/-- Once a finite extension certifies the current cylinder, ordinary
    single new-vertex moves give both roster coverage demands. This
    does not suppose that an arbitrary diagram extension exists for
    a dense set: the first local cylinder step is the separate
    finite-extension theorem in the printed proof. -/
theorem next_of_local
    (dense : ∀ i w, Legal L E E' w → ∃ t, Pre w t ∧ Legal L E E' t ∧ Cert i t)
    (left : ∀ w i, Legal L E E' w → ∃ j, Compatible L E E' w i j)
    (right : ∀ w j, Legal L E E' w → ∃ i, Compatible L E E' w i j)
    (hold : ∀ i u v, Pre u v → Cert i u → Cert i v) :
    ∀ i w, Legal L E E' w → ∃ t, Next L E E' Cert i w t := by
  intro i w h
  obtain ⟨s,ws,ls,c⟩ := dense i w h
  obtain ⟨k,si⟩ := left s i ls
  let t := appendPair s i k
  have st : Pre s t := append_pre _ _ _
  have lt' : Legal L E E' t := append_legal ls si
  obtain ⟨j,tj⟩ := right t i lt'
  let u := appendPair t j i
  have tu : Pre t u := append_pre _ _ _
  refine ⟨u,ws.trans (st.trans tu),append_legal lt' tj,⟨⟨k,?_⟩,⟨j,?_⟩⟩,
    hold _ _ _ (st.trans tu) c⟩
  · exact meets_mono tu ((meets_append _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩))
  · exact (meets_append _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)

/-- A finite raw event can certify a given indexed open requirement
    by ordinary set inclusion on actual internal points. -/
def Hit (B U : M.obj) (i w : N M) :=
  ∀ x, IU4102.row B w.v x → IU4102.row U i.v x

private theorem row_code {B k x : Γ → M.obj} (db : V A B) (dk : V A k) (dx : V A x) :
    D A (fun t => IU4102.row (B t) (k t) (x t)) := by
  apply D.ex
  let y := V.last A
  exact (((dk.up.ord y).mem db.up).congr (fun _ => (val_iff _ _ _).symm)).and (dx.up.mem y)

theorem hit_code {B U : Γ → M.obj} (dB : V A B) (dU : V A U)
    {i w : Γ → N M} (di : Num A i) (dw : Num A w) :
    D A (fun a => Hit (B a) (U a) (i a) (w a)) := by
  let x := V.last A
  exact D.all ((row_code dB.up dw.up.v x).imp
    (row_code dU.up di.up.v x))

/-- An arbitrary actual dense-Gδ on the signed finite chart yields
    one genuine internal numerical table of finite hit certificates.
    Every nonempty finite cylinder refines to a *nonempty* certified
    cylinder, and the final membership captured is exactly D. -/
theorem actual_core_certificates {X B D : M.obj}
    (core : IU4101.Core M.omega X B D)
    (closed : ∀ u v : N M, ∀ x, IU4102.row B (IU4101FiniteBasis.joinWord u v).v x ↔
       IU4102.row B u.v x ∧ IU4102.row B v.v x) :
    ∃ U H, IU4101.Matrix M.omega H ∧
      (∀ n w : N M, IU4102.val H n.v w.v ↔ Hit B U n w) ∧
      (∀ n w : N M, (∃ x, IU4102.row B w.v x) →
        ∃ v : N M, IU4102.val H n.v v.v ∧
          (∃ x, IU4102.row B v.v x) ∧
          ∀ x, IU4102.row B v.v x → IU4102.row B w.v x) ∧
      ∀ x, M.mem x D ↔ M.mem x X ∧
        ∀ n : N M, ∃ w : N M, IU4102.val H n.v w.v ∧ IU4102.row B w.v x := by
  obtain ⟨sub,U,g,opens,r⟩ := core
  obtain ⟨H,mh,ch⟩ := IU4101Dictionary.actual_matrix (Hit B U)
    (hit_code (V.const B) (V.const U))
  refine ⟨U,H,mh,ch,?_,fun x => ?_⟩
  · intro n w ex
    obtain ⟨z,zw,zu⟩ := (opens n.v n.ok).2 w.v w.ok ex
    obtain ⟨i,iw,zi,all⟩ := (opens n.v n.ok).1 z zu
    let j : N M := ⟨i,iw⟩
    let v := IU4101FiniteBasis.joinWord w j
    refine ⟨v,(ch _ _).mpr (fun x h => all _ ((closed _ _ _).mp h).2),
      ⟨z,(closed _ _ _).mpr ⟨zw,zi⟩⟩,fun x h => ((closed _ _ _).mp h).1⟩
  · change x ∈ D ↔ x ∈ X ∧ _
    rw [r]
    apply and_congr_right
    intro _
    constructor
    · intro h n
      obtain ⟨i,iw,ix,all⟩ := (opens n.v n.ok).1 x (h n.v n.ok)
      exact ⟨⟨i,iw⟩,(ch _ _).mpr all,ix⟩
    · intro h n nw
      obtain ⟨i,c,r⟩ := h ⟨n,nw⟩
      exact (ch _ _).mp c _ r

end IU4101SingleMatching
