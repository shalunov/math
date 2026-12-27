import IU4101FusionGraph

open IU4101DepthSort IU4101OrderedNumericWords IU4101RawNameCircuit IU4101CircuitExtension
open IU4101FiniteTreeExtension IU4101SelectedTail IU4101LimitLocation
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101ClosedShapeCode
open IU4101MatchingCertificate IU4101TypedGuardTests IU4101SignedBasis IU4101FiniteBasis
open IU4101CoreRequestSequence IU4101ActualRankQueries IU4101NumericBorel IU4102.Native Classical
noncomputable section
namespace IU4101Fusion
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 13000

variable (e : Context M) {C d : M.obj}

def Near (d : M.obj) (p : M.obj → Prop) :=
  ∃ r, Seen e.P e.R e.B e.E d r ∧
    ∀ z, M.mem z e.P.X → Seen e.P e.R e.B e.E z r → p (read M e.F z)

def join (u v : N M) :=
  cp (joinWord (lo u) (lo v))
    (cp (append (lo (hi u)) (lo (hi v))) (append (hi (hi u)) (hi (hi v))))

theorem holds_append (p : M.obj → N M → Prop) (x : M.obj) (u v : N M) :
    ListHolds p x (append u v) ↔ ListHolds p x u ∧ ListHolds p x v := by
  have eq (w : N M) : ListHolds p x w ↔ ∀ y, Member w y → p x y := by
    constructor
    · rintro h _ ⟨j,l,rfl⟩
      exact h j l
    · exact fun h j l => h _ ⟨j,l,rfl⟩
  simp only [eq,append_members]
  exact ⟨fun h => ⟨fun y m => h y (.inl m),fun y m => h y (.inr m)⟩,
    fun h y a => a.elim (h.1 y) (h.2 y)⟩

theorem join_seen (basis : Refined e.P C e.R) (x : M.obj) (u v : N M) :
    Seen e.P e.R e.B e.E x (join u v) ↔
    Seen e.P e.R e.B e.E x u ∧ Seen e.P e.R e.B e.E x v := by
  simp only [Seen,join,lo_cp,hi_cp,basis.join,holds_append]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1.1,h.2.2.1⟩,h.1.2,h.2.1.2,h.2.2.2⟩,
    fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2.1,h.2.2.1⟩,h.1.2.2,h.2.2.2⟩⟩

theorem near_true (basis : Refined e.P C e.R) (hd : M.mem d e.P.X)
    {p : M.obj → Prop} (h : ∀ x, p x) : Near e d p := by
  have holds (p : M.obj → N M → Prop) : ListHolds p d (topWord M) := by
    intro j l
    rw [topWord,lo_tab] at l
    exact (lt0 _ l).elim
  refine ⟨cp (topWord M) (cp (topWord M) (topWord M)),?_,fun _ _ _ => h _⟩
  simp only [Seen,lo_cp,hi_cp]
  exact ⟨(top_word_rows e.P basis d).mpr hd,holds _,holds _⟩

theorem near_map {p q : M.obj → Prop} (h : Near e d p) (f : ∀ x, p x → q x) :
    Near e d q := by
  obtain ⟨u,a,g⟩ := h
  exact ⟨u,a,fun z hz h => f _ (g z hz h)⟩

theorem near_and (basis : Refined e.P C e.R) {p q : M.obj → Prop}
    (hp : Near e d p) (hq : Near e d q) : Near e d (fun x => p x ∧ q x) := by
  obtain ⟨u,a,g⟩ := hp
  obtain ⟨v,b,f⟩ := hq
  refine ⟨join u v,(join_seen e basis d u v).mpr ⟨a,b⟩,fun z hz h => ?_⟩
  obtain ⟨m,n⟩ := (join_seen e basis z u v).mp h
  exact ⟨g z hz m,f z hz n⟩

/-- Collect the finitely many signed inlets by internal induction.
A standard externally finite intersection would not suffice. -/
theorem near_all (basis : Refined e.P C e.R) (hd : M.mem d e.P.X)
    {q : M.obj → N M → Prop} (dq : TruthRel q) (n : N M)
    (h : ∀ j : N M, j < n → Near e d (fun x => q x j)) :
    Near e d (fun x => ∀ j : N M, j < n → q x j) := by
  let prop := fun k : N M => k ≤ n → Near e d (fun x => ∀ j : N M, j < k → q x j)
  have code : D (base M) (fun x => prop (asN M x)) := by
    let A := base M
    let k := Num.norm (V.root M)
    apply D.imp (k.le (Num.const n))
    apply D.exN
    let u := Num.norm (V.last A)
    apply D.and (seen_code e.P e.R e.B e.E (V.const d) u)
    apply D.all
    let z := V.last A.up
    apply D.imp (z.mem (V.const e.P.X))
    apply D.imp (seen_code e.P e.R e.B e.E z u.up)
    apply D.allN
    let j := Num.norm (V.last A.up.up)
    exact (j.lt k.up.up.up).imp (dq ((V.const e.F).rd z.up) j)
  have init : prop 0 := fun _ => near_true e basis hd (fun _ j l => (lt0 j l).elim)
  have step (k : N M) (old : prop k) : prop (S k) := by
    intro l
    have kn := Sle.mp l
    refine near_map e (near_and e basis (old (le_of_lt kn)) (h _ kn)) (fun _ a j jh => ?_)
    rcases ltS.mp jh with rfl|f
    · exact a.2
    · exact a.1 _ f
  exact code.ind init step n (IU823FO.refl _)

/-- Only the individual raw predicates of the *prepared* point.
The equalities requested here do not involve a move or a target. -/
def LeafControl :=
  ∀ d, M.mem d e.P.X → ∀ i k n m, Near e d (fun x =>
    RawTest (read M e.F d) i k n m ↔ RawTest x i k n m)

def LocationControl :=
  ∀ d, M.mem d e.P.X → ∀ i k n p r c, M.mem i e.P.a → IU4102.lim i →
    M.mem k M.omega → M.mem n M.omega → IU4102.rel (read M e.F d) i k p →
    PhysicalLocation M.omega e.L e.W i p n r c →
    Near e d (fun x => ∃ y, IU4102.rel x i k y ∧ PhysicalLocation M.omega e.L e.W i y n r c)

theorem near_pin (basis : Refined e.P C e.R) (hd : M.mem d e.P.X)
    (leaf : LeafControl e) (path : LocationControl e) {w j : N M} {b : Bool}
    (pin : PinnedTest e.P e.L e.W (read M e.F d) w j b) :
    Near e d (fun x => PinnedTest e.P e.L e.W x w j b) := by
  rcases pin with (blank|⟨i,k,n,m,row,coord⟩)|bad
  · exact near_true e basis hd (fun _ => .inl (.inl blank))
  · cases coord with
    | bottom hv h x =>
      exact near_map e (leaf d hd i _ n m) (fun _ f =>
        .inl (.inr ⟨_,_,_,_,row,.bottom hv h (f.symm.trans x)⟩))
    | edge hs h t x =>
      exact near_map e (leaf d hd i _ _ m) (fun _ f =>
        .inl (.inr ⟨_,_,_,_,row,.edge hs h t (f.symm.trans x)⟩))
    | path li nw h ap cut t u v =>
      have aw {a : M.obj} (pin : Pinned e.P w i a k) : M.mem a M.omega := by
        obtain ⟨_,s,_,sa,_⟩ := pin
        exact sa ▸ s.ok
      apply near_map e (path d hd i _ n _ _ _ h.1 li (aw h) nw ap cut)
      rintro _ ⟨y,mv,loc⟩
      exact .inl (.inr ⟨_,_,_,_,row,.path li nw h mv loc t u v⟩)
  · exact near_true e basis hd (fun _ => .inr bad)

theorem near_agrees (basis : Refined e.P C e.R) (hd : M.mem d e.P.X)
    (leaf : LeafControl e) (path : LocationControl e) {w j b : N M}
    (g : AgreesAt e.P e.L e.W (read M e.F d) w j b) :
    Near e d (fun x => AgreesAt e.P e.L e.W x w j b) := by
  by_cases h : b = 0
  · exact near_map e (near_pin e basis hd leaf path (g.1 h))
      (fun _ p => ⟨fun _ => p,fun f => (f h).elim⟩)
  · exact near_map e (near_pin e basis hd leaf path (g.2 h))
      (fun _ p => ⟨fun f => (h f).elim,fun _ => p⟩)

theorem near_checked (basis : Refined e.P C e.R) (hd : M.mem d e.P.X)
    (leaf : LeafControl e) (path : LocationControl e) {w c : N M}
    (g : Checked e.P e.L e.W (read M e.F d) w c) :
    Near e d (fun x => Checked e.P e.L e.W x w c) := by
  let q (x : M.obj) (i : N M) := look c i ≠ 0 →
    AgreesAt e.P e.L e.W x w (lo (pred (look c i))) (hi (pred (look c i)))
  have code : TruthRel q := by
    intro Γ A x i dx di
    let r := (Num.const c).look di
    exact (r.eq (Num.const 0)).neg.imp (agrees_code e.P e.L e.W dx (Num.const w) r.pred.lo r.pred.hi)
  apply near_all e basis hd code
  intro i il
  by_cases h : look c i = 0
  · exact near_true e basis hd (fun _ f => (f h).elim)
  · exact near_map e (near_agrees e basis hd leaf path (g i il h)) (fun _ p _ => p)

/-- This is the pointwise inlet for the physical owner. It asks for
only one requested extension at this one fixed source, with no Borel
choice among possible extensions and no neighborhood uniformity. -/
def PhysicalStep :=
  ∀ d, M.mem d e.P.X → ∀ i w : N M, ClosedShape e.P e.L e.W w →
    ∃ u c s b : N M, Pre w u ∧ lo w < lo u ∧ ClosedShape e.P e.L e.W u ∧
      (CoreTime i → GuardHit e (hi i) c ∧ OrderedGuard e.P e.L e.W e.R u c s ∧
        Checked e.P e.L e.W (read M e.F d) u c) ∧
      (Forth i → active e.P (lo (hi i)) → ∃ j, Meets u (hi i) j) ∧
      (Back i → active e.P (lo (hi i)) → TargetUsed u (hi i)) ∧
      (ReadTime i → AgreesAt e.P e.L e.W (read M e.F d) u (hi i) b)

theorem local_of_physical (basis : Refined e.P C e.R)
    (source : IU4102.graph e.F (IU4102.el e.P.X) (IU4102.el e.P.X))
    (leaf : LeafControl e) (path : LocationControl e) (h : PhysicalStep e) :
    Local e := by
  intro d hd i w cl
  obtain ⟨u,c,s,b,p,l,g,core,forth,back,r⟩ := h d hd i w cl
  have c₁ : Near e d (fun x => CoreTime i → Checked e.P e.L e.W x u c) := by
    by_cases t : CoreTime i
    · exact near_map e (near_checked e basis hd leaf path (core t).2.2) (fun _ a _ => a)
    · exact near_true e basis hd (fun _ a => (t a).elim)
  have c₂ : Near e d (fun x => ReadTime i → AgreesAt e.P e.L e.W x u (hi i) b) := by
    by_cases t : ReadTime i
    · exact near_map e (near_agrees e basis hd leaf path (r t)) (fun _ a _ => a)
    · exact near_true e basis hd (fun _ a => (t a).elim)
  obtain ⟨v,see,all⟩ := near_and e basis c₁ c₂
  refine ⟨frame u c s v b,?_⟩
  simp only [LegalAt,Static,Tests,frame,observation,signBit,guardWord,roster,lo_cp,hi_cp]
  refine ⟨⟨p,l,g,(fun t => ⟨(core t).1,(core t).2.1⟩),forth,back,?_⟩,see⟩
  intro z hz y x f
  exact read_old source f ▸ all z hz y

open IU4101LimitSlotBorel

theorem path_of_leaf (basis : Refined e.P C e.R)
    (source : IU4102.graph e.F (IU4102.el e.P.X) (IU4102.el e.P.X))
    (leaf : LeafControl e) : LocationControl e := by
  intro d hd i k n p r c ia li kw nw ip here
  let q : N M := ⟨n,nw⟩
  have inX (t : M.obj) (ht : M.mem t e.P.X) := (IU4103.typed source (legal_read_old source ht)).2
  have rd := (e.P.raw _).mp (inX d hd)
  obtain ⟨f,if',kp⟩ := ip
  have gf := rd.limit _ _ if' li
  have pg := (IU4103.typed gf kp).2
  let T (x : M.obj) (j : N M) := RawTest x i k j.v (read M p j.v)
  have dt : TruthRel T := fun a j =>
    raw_test_code a (V.const _) (V.const _) j.v ((V.const p).rd j.v)
  have tests : Near e d (fun x => ∀ j : N M, j < S q → T x j) := by
    apply near_all e basis hd dt
    intro j _
    have h : T (read M e.F d) j :=
      (rawTestDigit rd if' gf kp (.inr li)).mpr (legal_read_old pg j.ok)
    exact near_map e (leaf d hd i k j.v (read M p j.v)) (fun _ a => a.mp h)
  obtain ⟨u,seen,work⟩ := tests
  refine ⟨u,seen,?_⟩
  intro t ht st
  have rt := (e.P.raw _).mp (inX t ht)
  obtain ⟨g,ig⟩ := IU4103.total rt.family ia
  have gg := rt.limit _ _ ig li
  obtain ⟨y,ky⟩ := IU4103.total gg kw
  have yg := (IU4103.typed gg ky).2
  have wp := raw_word_spec pg q
  have wy := raw_word_spec yg q
  have eq : word y q = word p q := by
    apply IU311Internal.On.ext wy.1.1 wp.1.1
    intro j hj
    let a : N M := ⟨j,IU311Internal.bounded_nat _ _ hj⟩
    have v := (rawTestDigit rt ig gg ky (.inr li)).mp (work t ht st a hj)
    exact (wy.2 a hj).trans ((read_old yg v).trans (wp.2 a hj).symm)
  obtain ⟨u',b,nr,pt,wb,bk⟩ := here
  have h : word y q = u' := eq.trans (word_exact e.P.H (n:=q) pt)
  refine ⟨y,⟨g,ig,ky⟩,u',b,nr,?_,wb,bk⟩
  refine ⟨(S q).v,(S q).ok,fun j => IU633FO.succMem (i:=q) (x:=j),?_⟩
  exact h ▸ word_past y q

theorem local_of_leaves (basis : Refined e.P C e.R)
    (source : IU4102.graph e.F (IU4102.el e.P.X) (IU4102.el e.P.X))
    (leaf : LeafControl e) (h : PhysicalStep e) : Local e :=
  local_of_physical e basis source leaf (path_of_leaf e basis source leaf) h

end IU4101Fusion
