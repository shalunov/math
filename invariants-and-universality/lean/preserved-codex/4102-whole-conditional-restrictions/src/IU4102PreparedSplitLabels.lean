import IU4102PreparedSplit

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native IU4101InternalEnumeration
open IU4101LimitLocation IU4101ZeroPrefix Classical
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M) {D₀ d t i c c' : M.obj}

def Matched (b : Book M) (d t i : M.obj) (k : N M) :=
  ∃ l, SameView b d t i k l

theorem matched_code (b : Book M) (d t i : M.obj) {u : Γ → N M} (du : Num A u) :
    D A (fun x => Matched b d t i (u x)) :=
  D.exN (view_code b d t i du.up (Num.norm (V.last A)))

def mate (b : Book M) (d t i : M.obj) (k : N M) :=
  pick 0 (SameView b d t i k)

theorem mate_code (b : Book M) (d t i : M.obj) {u : Γ → N M} (du : Num A u) :
    Num A (fun x => mate b d t i (u x)) :=
  Num.pick (view_code b d t i du.up (Num.norm (V.last A)))

theorem mate_read (act : Actual s h D₀) (ht : M.mem t s.P.X) (ia : M.mem i s.P.a)
    {k : N M} (hk : Matched (bookOf s h) d t i k) :
    SameView (bookOf s h) d t i k (mate (bookOf s h) d t i k) := by
  obtain ⟨l,ok⟩ := hk
  unfold mate
  rw [pick_spec ok (fun _ p => view_unique s h act ht ia p ok)]
  exact ok

/-- Number an arbitrary unbounded definable subset of the true slot set in M. -/
theorem indices (P : N M → Prop) (defP : D (base M) (fun x => P (asN M x)))
    (many : ∀ n : N M, ∃ j, n ≤ j ∧ P j) :
    ∃ c, IU4103.maps c M.omega M.omega ∧ IU4101.inj c ∧
      ∀ j : N M, (∃ m, IU4102.val c m j.v) ↔ P j := by
  obtain ⟨U,hU⟩ := IU823FO.sep M.omega defP
  have read (j : N M) : M.mem j.v U ↔ P j := by
    simp only [hU,j.ok,asN_v,true_and]
  have hu : Unbounded U := by
    intro n
    obtain ⟨j,l,hj⟩ := many n
    exact ⟨j,l,(read j).mpr hj⟩
  obtain ⟨c,gc,ic,cover⟩ := actual_enumeration (fun x hx => ((hU x).mp hx).1) hu
  have graph : IU4103.maps c M.omega M.omega := by
    refine ⟨?_,gc.2⟩
    intro p hp
    obtain ⟨x,y,xw,yU,pr⟩ := gc.1 p hp
    exact ⟨x,y,xw,((hU y).mp yU).1,pr⟩
  exact ⟨c,graph,ic,fun j => ⟨fun ⟨_,mj⟩ => (read j).mp (IU4103.typed gc mj).2,
    fun p => cover _ ((read j).mpr p)⟩⟩

theorem enumerate_matches (act : Actual s h D₀) (hd : M.mem d s.P.X) (ht : M.mem t s.P.X)
    (ia : M.mem i s.P.a)
    (many : ∀ n : N M, ∃ j, n ≤ j ∧ Matched (bookOf s h) d t i j) :
    ∃ c c', IU4103.maps c M.omega M.omega ∧ IU4101.inj c ∧
      IU4103.maps c' M.omega M.omega ∧ IU4101.inj c' ∧
      ∀ k l : N M, SharedIndex c c' k.v l.v ↔ SameView (bookOf s h) d t i k l := by
  let b := bookOf s h
  obtain ⟨c,gc,ic,pc⟩ := indices _ (matched_code b d t i (Num.norm (V.root M))) many
  let f := mate b d t i
  obtain ⟨c',gc',rd⟩ := graph_exact M.omega (P:=IU4102.el M.omega)
    (mate_code b d t i (Num.norm ((V.const c).rd (V.root M)))).v
    (fun _ _ => N.ok _)
  have ev (m : M.obj) (k : N M) (mk : IU4102.val c m k.v) :
      IU4102.val c' m (f k).v := by
    apply (rd _ _).mpr
    exact ⟨(IU4103.typed gc mk).1,by rw [read_old gc mk,asN_v]⟩
  have sync (m : M.obj) (k l : N M) (mk : IU4102.val c m k.v) (ml : IU4102.val c' m l.v) :
      SameView b d t i k l := by
    have e : l = f k := N.ext (IU4103.unique gc' ml (ev m k mk))
    exact e.symm ▸ mate_read s h act ht ia ((pc k).mp ⟨m,mk⟩)
  refine ⟨c,c',gc,ic,gc',?_,fun k l => ⟨fun ⟨m,mk,ml⟩ => sync m k l mk ml,?_⟩⟩
  · intro m n l ml nl
    obtain ⟨k,mk⟩ := IU4103.total gc (IU4103.typed gc' ml).1
    obtain ⟨j,nj⟩ := IU4103.total gc (IU4103.typed gc' nl).1
    let v : N M := ⟨l,(IU4103.typed gc' ml).2⟩
    let x : N M := ⟨k,(IU4103.typed gc mk).2⟩
    let y : N M := ⟨j,(IU4103.typed gc nj).2⟩
    have e := view_unique s h act hd ia (swap_view b (sync m x v mk ml))
      (swap_view b (sync n y v nj nl))
    have e' : k = j := congrArg N.v e
    exact ic m n j (e' ▸ mk) nj
  · intro match'
    obtain ⟨m,mk⟩ := (pc k).mpr ⟨l,match'⟩
    have ml := ev m k mk
    exact ⟨m,mk,(view_unique s h act ht ia (sync m k (f k) mk ml) match') ▸ ml⟩

theorem root_labels (none : ∀ m n, Siblings M.omega s.P.a s.L s.W i m n)
    (gc : IU4103.maps c M.omega M.omega) (ic : IU4101.inj c)
    (cover : ∀ k : N M, (∃ m, IU4102.val c m k.v) ↔ Matched (bookOf s h) d t i k)
    (on : ∀ k : N M, Matched (bookOf s h) d t i k ↔ OnShared (bookOf s h) d t i k)
    (priv : Private (bookOf s h) d t i → ∀ n : N M, ∃ j, n ≤ j ∧ ¬ OnShared (bookOf s h) d t i j) :
    SharedLabels M.omega s.P.a s.L s.W i c (Private (bookOf s h) d t i) := by
  refine ⟨gc,ic,fun k l _ => none k l,?_,?_,?_⟩
  · intro x _
    refine ⟨c,⟨?_,gc.2⟩,ic⟩
    intro p hp
    obtain ⟨m,l,mw,lw,pr⟩ := gc.1 p hp
    exact ⟨m,l,mw,⟨⟨lw,none x l⟩,m,p,hp,pr⟩,pr⟩
  · intro no l lw
    let k : N M := ⟨l,lw⟩
    refine (cover k).mpr ((on k).mpr ((onShared_iff _).mpr ?_))
    intro j _
    exact Classical.byContradiction fun absent => no ⟨_,present _ _ _ _ _,absent⟩
  · intro yes x _
    have many (n : N M) : ∃ j, n ≤ j ∧ ¬ Matched (bookOf s h) d t i j := by
      obtain ⟨j,bnd,no⟩ := priv yes n
      exact ⟨j,bnd,fun m => no ((on j).mp m)⟩
    obtain ⟨g,gg,ig,rg⟩ := indices _ (matched_code (bookOf s h) d t i (Num.norm (V.root M))).neg many
    refine ⟨g,⟨?_,gg.2⟩,ig⟩
    intro p hp
    obtain ⟨m,l,mw,lw,pr⟩ := gg.1 p hp
    let k : N M := ⟨l,lw⟩
    exact ⟨m,l,mw,⟨⟨lw,none x l⟩,fun hit => (rg k).mp ⟨m,p,hp,pr⟩ ((cover k).mp hit)⟩,pr⟩

theorem root_pair (act : Actual s h D₀) (hd : M.mem d s.P.X) (ht : M.mem t s.P.X)
    (ia : M.mem i s.P.a) (none : ∀ m n, Siblings M.omega s.P.a s.L s.W i m n)
    (on : ∀ k : N M, Matched (bookOf s h) d t i k ↔ OnShared (bookOf s h) d t i k)
    (on' : ∀ k : N M, Matched (bookOf s h) t d i k ↔ OnShared (bookOf s h) t d i k)
    (common : ∀ n : N M, ∃ j, n ≤ j ∧ OnShared (bookOf s h) d t i j)
    (priv : Private (bookOf s h) d t i → ∀ n : N M, ∃ j, n ≤ j ∧ ¬ OnShared (bookOf s h) d t i j)
    (priv' : Private (bookOf s h) t d i → ∀ n : N M, ∃ j, n ≤ j ∧ ¬ OnShared (bookOf s h) t d i j) :
    ∃ c c', SharedLabels M.omega s.P.a s.L s.W i c (Private (bookOf s h) d t i) ∧
      SharedLabels M.omega s.P.a s.L s.W i c' (Private (bookOf s h) t d i) ∧
      ∀ k l : N M, SharedIndex c c' k.v l.v ↔ SameView (bookOf s h) d t i k l := by
  have many (n : N M) : ∃ j, n ≤ j ∧ Matched (bookOf s h) d t i j := by
    obtain ⟨j,bnd,hj⟩ := common n
    exact ⟨j,bnd,(on j).mpr hj⟩
  obtain ⟨c,c',gc,ic,gc',ic',eq⟩ := enumerate_matches s h act hd ht ia many
  refine ⟨c,c',root_labels s h none gc ic ?_ on priv,root_labels s h none gc' ic' ?_ on' priv',eq⟩
  · intro k
    constructor
    · rintro ⟨m,mk⟩
      obtain ⟨l,ml⟩ := IU4103.total gc' (IU4103.typed gc mk).1
      let v : N M := ⟨l,(IU4103.typed gc' ml).2⟩
      exact ⟨v,(eq k v).mp ⟨m,mk,ml⟩⟩
    rintro ⟨l,hit⟩
    obtain ⟨m,mk,_⟩ := (eq k l).mpr hit
    exact ⟨m,mk⟩
  · intro l
    constructor
    · rintro ⟨m,ml⟩
      obtain ⟨k,mk⟩ := IU4103.total gc (IU4103.typed gc' ml).1
      let v : N M := ⟨k,(IU4103.typed gc mk).2⟩
      exact ⟨v,swap_view _ ((eq v l).mp ⟨m,mk,ml⟩)⟩
    rintro ⟨k,hit⟩
    obtain ⟨m,_,ml⟩ := (eq k l).mpr (swap_view _ hit)
    exact ⟨m,ml⟩

theorem zero_rel (act : Actual s h D₀) (d : M.obj) (k : N M) (x : M.obj) :
    IU4102.rel (prepared (bookOf s h) d) s.z k.v x ↔
      x = rawPath s.z (prepared (bookOf s h) d) k := by
  have dx := prepared_mem _ (native_data s h act).2 d
  have g := ((s.P.raw _).mp dx).family
  have roster := physical_zero_roster (P:=s.P) s.za s.zero dx
  constructor
  · rintro ⟨f,zf,fx⟩
    rw [← read_old g zf] at fx
    exact (read_old roster fx).symm
  rintro rfl
  exact ⟨_,legal_read_old g s.za,legal_read_old roster k.ok⟩

/-- The internal common labels match exactly the actual zero payloads.
Each side has infinitely many private slots precisely when it has a
letter outside the intersection. -/
theorem zero_pair (act : Actual s h D₀) (hd : M.mem d s.P.X) (ht : M.mem t s.P.X) :
    ∃ c c', SharedLabels M.omega s.P.a s.L s.W s.z c (Private (bookOf s h) d t s.z) ∧
      SharedLabels M.omega s.P.a s.L s.W s.z c' (Private (bookOf s h) t d s.z) ∧
      SharedData (prepared (bookOf s h) d) (prepared (bookOf s h) t) s.z c c' ∧
      (∀ k l : N M, SharedIndex c c' k.v l.v ↔ SameView (bookOf s h) d t s.z k l) ∧
      ∀ k l : N M, SharedIndex c c' k.v l.v ↔
        rawPath s.z (prepared (bookOf s h) d) k = rawPath s.z (prepared (bookOf s h) t) l := by
  obtain ⟨u,v,hu,hv,eq⟩ := root_pair s h act hd ht s.za (zero_siblings s)
    (fun _ => zero_shared s h act ht) (fun _ => zero_shared s h act hd)
    (zero_common_many s h act hd t) (zero_private_many s h act hd) (zero_private_many s h act ht)
  have exactPath (k l : N M) := (eq k l).trans (zero_path s h act hd ht)
  refine ⟨u,v,hu,hv,?_,eq,exactPath⟩
  intro k l pair x
  obtain ⟨m,mk,ml⟩ := pair
  let a : N M := ⟨k,(IU4103.typed hu.labels mk).2⟩
  let b : N M := ⟨l,(IU4103.typed hv.labels ml).2⟩
  exact (zero_rel s h act d a x).trans (by
    rw [(exactPath a b).mp ⟨m,mk,ml⟩]
    exact (zero_rel s h act t b x).symm)

#print axioms enumerate_matches
#print axioms root_pair
#print axioms zero_pair
end IU4102PreparedSplit
