import IU4101GroundCommon
import IU4101InternalReductionSoundness
set_option autoImplicit false
set_option relaxedAutoImplicit false
open IU16410 IU823FO IU4101Fusion IU4101RawPayload IU4101ADRecoding
open IU4101Dictionary IU4101ProductRows IU4101Cantor
open InvariantsUniversality.Chapter6.InternalJ
noncomputable section
namespace IU4101CodedForce.Ground
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

/-- An address stores a depth and a stack of column numbers. Reading a
bit walks up the stack, re-pairing each digit in the dictionary order. -/
def advance (_ s : N M) := cp (hi (lo s)) (cp (lo (lo s)) (hi s))
def locate (x b : N M) := hi (iter (cp (hi x) b) advance (lo x))
def descend (x n : N M) := cp (S (lo x)) (cp n (hi x))
def origin (M : Model.{u}) : N M := cp 0 0

theorem advance_code : Step (M := M) advance :=
  fun _ ds => ds.lo.hi.cp (ds.lo.lo.cp ds.hi)

theorem walk_code {s n : Γ → N M} (ds : Num A s) (dn : Num A n) :
    Num A (fun t => iter (s t) advance (n t)) :=
  Num.iter (s := fun _ => advance) ds dn
    (advance_code (Num.norm (V.last A).up) (Num.norm (V.last A.up)))

theorem locate_code {x b : Γ → N M} (dx : Num A x) (db : Num A b) :
    Num A (fun t => locate (x t) (b t)) := (walk_code (dx.hi.cp db) dx.lo).hi

theorem descend_code {x n : Γ → N M} (dx : Num A x) (dn : Num A n) :
    Num A (fun t => descend (x t) (n t)) := dx.lo.s.cp (dn.cp dx.hi)

theorem locate_origin (b : N M) : locate (origin M) b = b := by
  unfold locate origin
  rw [lo_cp,iter_zero _ advance_code,hi_cp]

theorem advance_first (s n : N M) :
    iter s advance (S n) = iter (advance 0 s) advance n := by
  apply D.ind (r := fun k => iter s advance (S k) = iter (advance 0 s) advance k) _ _ _ n
  · let k := Num.norm (V.root M)
    exact (walk_code (Num.const s) k.s).eq (walk_code (Num.const _) k)
  · rw [iter_succ _ advance_code,iter_zero _ advance_code,iter_zero _ advance_code]
  · intro k e
    rw [iter_succ _ advance_code,iter_succ (advance 0 s) advance_code,e]
    rfl

theorem locate_descend (x n b : N M) : locate (descend x n) b = locate x (cp n b) := by
  unfold locate descend
  rw [lo_cp,hi_cp,advance_first]
  have h : advance 0 (cp (cp n (hi x)) b) = cp (hi x) (cp n b) := by
    unfold advance
    rw [lo_cp,lo_cp,hi_cp,hi_cp]
  rw [h]

def children (x : N M) := graphSet M.omega (fun n => (descend x (asN M n)).v)
def addresses (M : Model.{u}) := graphSet M.omega (fun x => children (asN M x))

theorem children_code {x : Γ → N M} (dx : Num A x) :
    V A (fun t => children (x t)) :=
  graphSet_code (V.const M.omega) (descend_code dx.up (Num.norm (V.last A))).v

theorem addresses_spec (M : Model.{u}) :
    Branches M.omega M.omega (addresses M) ∧
    ∀ x n : N M, ∀ u, IU4102.rel (addresses M) x.v n.v u ↔ u = (descend x n).v := by
  obtain ⟨g,f⟩ := built_graph M.omega (P := fun _ => True)
    (children_code (Num.norm (V.root M))) (fun _ _ => trivial)
  have cg (x : N M) := built_graph M.omega (P := fun _ => True)
    (descend_code (Num.const x) (Num.norm (V.root M))).v (fun _ _ => trivial)
  refine ⟨⟨g,?_⟩,?_⟩
  · intro x k h
    obtain ⟨_,rfl⟩ := (f x k).mp h
    refine ⟨(cg (asN M x)).1,fun n u v => ?_⟩
    obtain ⟨_,rfl⟩ := ((cg (asN M x)).2 n u).mp v
    exact (descend _ _).ok
  · intro x n u
    constructor
    · rintro ⟨k,xk,nu⟩
      obtain ⟨_,e⟩ := (f x.v k).mp xk
      rw [asN_v] at e
      subst k
      simpa only [asN_v] using (((cg x).2 n.v u).mp nu).2
    · intro h
      refine ⟨children x,(f x.v _).mpr ⟨x.ok,?_⟩,((cg x).2 n.v u).mpr ⟨n.ok,?_⟩⟩
      · rw [asN_v]
      · rwa [asN_v]


/-- A finite canonical test sees the positive bit. -/
def Mark (x b k : N M) : Prop :=
  locate x b < lo k ∧ IU823FO.bool (look k (locate x b)) = 1

theorem mark_code {x b k : Γ → N M} (dx : Num A x) (db : Num A b) (dk : Num A k) :
    D A (fun t => Mark (x t) (b t) (k t)) :=
  ((locate_code dx db).lt dk.lo).and ((dk.look (locate_code dx db)).bool.eq (Num.const 1))

theorem mark_read (x b : N M) (r : Real M) :
    bit r (locate x b) = 1 ↔ ∃ k : N M, Canonical k ∧ Fits r k ∧ Mark x b k := by
  constructor
  · intro h
    let k := node r (S (locate x b))
    have hk : locate x b < lo k := by
      unfold k node
      rw [lo_tab]
      exact next _
    have fit := node_fits r (S (locate x b))
    exact ⟨k,canonical_of_node _ _,fit,hk,(fit _ hk).symm.trans h⟩
  · rintro ⟨k,_,f,h,b'⟩
    exact (f _ h).trans b'

def Observation (O R : M.obj) (x b : N M) (p : M.obj) : Prop :=
  ∃ k : N M, Mark x b k ∧ OutputTruth M.omega O R k.v p

theorem observation_code {x b : Γ → N M} {p : Γ → M.obj} (O R : M.obj)
    (dx : Num A x) (db : Num A b) (dp : V A p) :
    D A (fun t => Observation O R (x t) (b t) (p t)) := by
  apply D.exN
  let k := Num.norm (V.last A)
  apply D.and (mark_code dx.up db.up k)
  have d : D A.up (fun t => ∃ n : N M, M.atPair O ((asN M t.2).v) n.v ∧ M.atPair R n.v (p t.1)) := by
    apply D.exN
    let n := Num.norm (V.last A.up)
    exact ((k.up.v.ord n.v).mem (V.const O)).and ((n.v.ord dp.up.up).mem (V.const R))
  apply d.congr
  intro t
  constructor
  · rintro ⟨n,a,h⟩
    exact ⟨n.v,n.ok,(val_iff _ _ _).mpr a,(val_iff _ _ _).mpr h⟩
  · rintro ⟨n,nw,a,h⟩
    exact ⟨⟨n,nw⟩,(val_iff _ _ _).mp a,(val_iff _ _ _).mp h⟩

def Seen (P O R : M.obj) (x : N M) (z : M.obj) :=
  ∃ (b : N M) (p : M.obj), M.mem p P ∧ z = M.ordered b.v p ∧ Observation O R x b p

theorem seen_code (P O R : M.obj) {x : Γ → N M} {z : Γ → M.obj}
    (dx : Num A x) (dz : V A z) : D A (fun t => Seen P O R (x t) (z t)) := by
  apply D.exN
  apply D.ex
  let b := Num.norm (V.last A).up
  let p := V.last A.up
  exact (p.mem (V.const P)).and ((dz.up.up.eq (b.v.ord p)).and
    (observation_code O R dx.up.up b p))

def observed (P O R : M.obj) (x : N M) :=
  pick M.empty (fun S => ∀ z, M.mem z S ↔ Seen P O R x z)

def observations (P O R : M.obj) :=
  graphSet M.omega (fun x => observed P O R (asN M x))

theorem observed_code (P O R : M.obj) {x : Γ → N M} (dx : Num A x) :
    V A (fun t => observed P O R (x t)) :=
  V.pick (V.const M.empty) (D.all (((V.last A.up).mem (V.last A).up).iff
    (seen_code P O R dx.up.up (V.last A.up))))

theorem observed_spec (H : IU4102.ZF M.obj) (P O R : M.obj) (x : N M) (z : M.obj) :
    M.mem z (observed P O R x) ↔ Seen P O R x z := by
  obtain ⟨B,hB⟩ := IU4103.pairBound H M.omega P
  obtain ⟨U,hU⟩ := sep B (seen_code P O R (Num.const x) (V.root M))
  have e : ∀ z, M.mem z U ↔ Seen P O R x z := by
    intro t
    refine (hU t).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨b,p,hp,eq,_⟩ := h
    exact hB b.v p t b.ok hp ((pair_iff _ _ _).mpr eq)
  have eq : observed P O R x = U :=
    pick_spec e (fun W hW => M.ext _ _ fun t => (hW t).trans (e t).symm)
  exact eq.symm ▸ e z


theorem observations_spec (H : IU4102.ZF M.obj) (P O R x b p : M.obj) :
    IU4102.rel (observations P O R) x b p ↔ M.mem x M.omega ∧ M.mem b M.omega ∧
      M.mem p P ∧ Observation O R (asN M x) (asN M b) p := by
  obtain ⟨_,f⟩ := built_graph M.omega (P := fun _ => True)
    (observed_code P O R (Num.norm (V.root M))) (fun _ _ => trivial)
  constructor
  · rintro ⟨U,xu,v⟩
    obtain ⟨xw,e⟩ := (f x U).mp xu
    subst U
    obtain ⟨b',p',hp,eq,h⟩ := (observed_spec H P O R (asN M x) (M.ordered b p)).mp
      ((val_iff _ _ _).mp v)
    obtain ⟨rfl,rfl⟩ := op_inj eq
    exact ⟨xw,b'.ok,hp,by rwa [asN_v]⟩
  · rintro ⟨xw,bw,hp,h⟩
    refine ⟨observed P O R (asN M x),(f x _).mpr ⟨xw,rfl⟩,(val_iff _ _ _).mpr
      ((observed_spec H P O R (asN M x) (M.ordered b p)).mpr ?_)⟩
    have eb : asN M b = (⟨b,bw⟩ : N M) := asN_v (⟨b,bw⟩ : N M)
    exact ⟨⟨b,bw⟩,p,hp,rfl,eb ▸ h⟩

theorem observations_down (H : IU4102.ZF M.obj) {P G E Atom R : M.obj} (O : M.obj)
    (fp : Frame P G)
    (ev : ∀ n, M.mem n M.omega → ∀ p, IU4102.val R n p ↔ NorTruth P G E Atom R n p) :
    PositiveDown P G (observations P O R) := by
  intro x b p q _ pq h
  obtain ⟨xw,bw,_,k,m,v⟩ := (observations_spec H P O R x b p).mp h
  exact (observations_spec H P O R x b q).mpr ⟨xw,bw,pq.1,k,m,outputTruth_down fp ev pq.1 pq.2 v⟩

/-- Only the actual realization's evaluation agreement is used. The
filter need not meet every dense set in the ground universe. -/
theorem observe_realized (H : IU4102.ZF M.obj) {P G O R F S : M.obj}
    (fil : DirectedFilter P G F)
    (hit : ∀ n, M.mem n S ↔ M.mem n M.omega ∧ ∃ q, M.mem q F ∧ IU4102.val R n q)
    {r : Real M} (read : ∀ k : N M, IU4101.Reads M.omega O S k.v ↔ Canonical k ∧ Fits r k)
    (x b : N M) :
    bit r (locate x b) = 1 ↔
      ∃ p, M.mem p F ∧ IU4102.rel (observations P O R) x.v b.v p := by
  rw [mark_read]
  constructor
  · rintro ⟨k,c,f,m⟩
    obtain ⟨p,pf,v⟩ := (realized_output_reads hit).mp ((read k).mpr ⟨c,f⟩)
    refine ⟨p,pf,(observations_spec H P O R x.v b.v p).mpr ⟨x.ok,b.ok,fil.1 p pf,?_⟩⟩
    rw [asN_v,asN_v]
    exact ⟨k,m,v⟩
  · rintro ⟨p,pf,h⟩
    have obs := ((observations_spec H P O R x.v b.v p).mp h).2.2.2
    rw [asN_v,asN_v] at obs
    obtain ⟨k,m,v⟩ := obs
    obtain ⟨c,f⟩ := (read k).mp ((realized_output_reads hit).mpr ⟨p,pf,v⟩)
    exact ⟨k,c,f,m⟩

end IU4101CodedForce.Ground

