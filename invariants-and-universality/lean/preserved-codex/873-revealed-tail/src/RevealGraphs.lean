import RevealEvent
/-! Physical graphs. The single global index restricts to an internal
injection on each fibre, even after forgetting the tag. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IURevealed
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4200000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k l : Γ → N M} {x y z : Γ → Real M} {f g : Γ → M.obj}
variable {P G B : M.obj} {C : Real M} {m d r : N M}


def ExactOn (G B P : M.obj) (r d : N M) :=
  ∀ x y i, OnCore B x i → Rel G x y → Eventually P r d x y i

def indexValue (G P : M.obj) (r d : N M) (x : Real M) (i : N M) :=
  (encode P r d x (obs G x) i).v

def inverseValue (P : M.obj) (d : N M) (y : Real M) (a : N M) :=
  mark (recover P d y a) (lo a)
def depthKey (G B P : M.obj) (r d : N M) (y : Real M) (u : N M) :=
  cp (lo u) (hi u) = u ∧ Attained G B P r d y (lo u)
def wordValue (P : M.obj) (d : N M) (y : Real M) (u : N M) :=
  (decode P d y (lo u) (hi u)).v

/-- The decoder has no graph entries off its attained domain. The depth
reader has one entry for each valid observation, index and further depth. -/
def Tables (G B P : M.obj) (r d : N M) (I R W : M.obj) :=
  GraphOn I (OnCore B) (indexValue G P r d) ∧
  GraphOn R (Attained G B P r d) (inverseValue P d) ∧
  GraphOn W (depthKey G B P r d) (wordValue P d)

theorem build_tables (G B P : M.obj) (r d : N M) : ∃ I R W, Tables G B P r d I R W := by
  obtain ⟨I,a⟩ := graph_on M.omega (Q:=OnCore B) (F:=indexValue G P r d)
    (fun x i => (x.v.ord i.v).mem (V.const _))
    (fun x i => (encodeD _ _ _ x (obsV G x) i).v) (fun _ _ _ => (encode _ _ _ _ _ _).ok)
  obtain ⟨R,b⟩ := graph_on (markSpace M) (Q:=Attained G B P r d) (F:=inverseValue P d)
    (attainedD G B P r d)
    (fun y i => (recoverV P d y i).v.ord i.lo.v) (fun _ _ _ => mark_in _ _)
  obtain ⟨W,c⟩ := graph_on M.omega (Q:=depthKey G B P r d) (F:=wordValue P d)
    (fun y u => ((u.lo.cp u.hi).eq u).and (attainedD _ _ _ _ _ y u.lo))
    (fun y u => (decodeD _ _ y u.lo u.hi).v)
    (fun _ _ _ => (decode _ _ _ _ _).ok)
  exact ⟨I,R,W,a,b,c⟩

variable {I R W : M.obj}
theorem Tables.index_at (t : Tables G B P r d I R W) (g : Borel G C)
    {x y : Real M} (l : Rel G x y) (i : N M) (a : M.obj) :
    M.mem (M.ordered (mark x i) a) I ↔ OnCore B x i ∧ a = (encode P r d x y i).v := by
  rw [t.1.atKey, indexValue, obs_eq g l]

theorem Tables.inverse_at (t : Tables G B P r d I R W) (g : Borel G C)
    (hd : 0 < d) (p : Predictor P m r d) (u : ExactOn G B P r d)
    (x y : Real M) (i a : N M) :
    M.mem (M.ordered (mark y a) (mark x i)) R ↔
    Rel G x y ∧ M.mem (M.ordered (mark x i) a.v) I := by
  rw [t.2.1.atKey]
  constructor
  · rintro ⟨⟨z,j,v,h,rfl⟩,e⟩
    rw [inverseValue,recovered hd p (u _ _ _ v h),encode,lo_cp] at e
    obtain ⟨rfl,rfl⟩ := mark_inj e
    exact ⟨h,(t.index_at g h _ _).mpr ⟨v,rfl⟩⟩
  rintro ⟨h,l⟩
  obtain ⟨v,e⟩ := (t.index_at g h _ _).mp l
  obtain rfl := N.ext e
  exact ⟨⟨x,i,v,h,rfl⟩,by rw [inverseValue,recovered hd p (u _ _ _ v h),encode,lo_cp]⟩

theorem Tables.words_at (t : Tables G B P r d I R W) (p : Predictor P m r d)
    (u : ExactOn G B P r d) {x y : Real M} {i : N M} (v : OnCore B x i)
    (h : Rel G x y) (j : N M) :
    read M W (mark y (cp (encode P r d x y i) j)) =
      (priorWord r d x (plus (cutoff P r d x y i) j)).v := by
  let a := encode P r d x y i
  have q : depthKey G B P r d y (cp a j) := by
    rw [depthKey,lo_cp,hi_cp];exact ⟨rfl,x,i,v,h,rfl⟩
  rw [t.2.2.lookup q,wordValue,lo_cp,hi_cp]
  exact congrArg N.v (decode_prefix p (u _ _ _ v h) j)

def Fibre (G B : M.obj) (y : Real M) (w : M.obj) :=
  ∃ x i, w = mark x i ∧ OnCore B x i ∧ Rel G x y

/-- The graph J is the restriction of I, with domain precisely the marked
inputs over y, range in the model's omega, and no repeated values. -/
def FibreInjection (G B I : M.obj) (y : Real M) (J : M.obj) :=
  (∀ t, M.mem t J ↔ ∃ w, Fibre G B y w ∧ t = M.ordered w (read M I w)) ∧
  (∀ w, Fibre G B y w → M.mem (read M J w) M.omega ∧ read M J w = read M I w) ∧
  ∀ w z, Fibre G B y w → Fibre G B y z → read M J w = read M J z → w = z

theorem fibreD (G B : M.obj) (y : Real M) : D (base M) (Fibre G B y) := by
  apply D.exR;apply D.exN
  let x := (RV.view (V.last (base M))).up
  let i := Num.norm (V.last (base M).up)
  let w := x.v.ord i.v
  exact ((V.root M).up.up.eq w).and ((w.mem (V.const _)).and (relD (V.const _) x (RV.const _)))

theorem Tables.fibre (t : Tables G B P r d I R W) (g : Borel G C)
    (hd : 0 < d) (p : Predictor P m r d) (u : ExactOn G B P r d) (y : Real M) :
    ∃ J, FibreInjection G B I y J := by
  obtain ⟨D₀,s⟩ := sep B (fibreD G B y)
  have dom (w) : M.mem w D₀ ↔ Fibre G B y w := by
    rw [s]
    refine ⟨And.right,fun l => ⟨?_,l⟩⟩
    obtain ⟨x,i,rfl,e,_⟩ := l
    exact e
  obtain ⟨J,h⟩ := IU823FO.replace D₀ ((V.root M).ord ((V.const I).rd (V.root M)))
  have q (w) (e : Fibre G B y w) : read M J w = read M I w := by
    apply pick_spec (p:=M.atPair J w) ((h _).mpr ⟨w,(dom w).mpr e,rfl⟩)
    intro z l
    obtain ⟨v,_,a⟩ := (h _).mp l
    obtain ⟨rfl,j⟩ := op_inj (M:=M) a
    exact j
  refine ⟨J,fun a => by simpa only [dom] using h a,fun w e => ⟨?_,q _ e⟩,?_⟩
  · rw [q _ e]
    obtain ⟨x,i,rfl,w,_⟩ := e
    rw [t.1.lookup w]
    exact (encode _ _ _ _ _ _).ok
  intro w z b c l
  rw [q _ b,q _ c] at l
  obtain ⟨x,i,rfl,e,f⟩ := b
  obtain ⟨v,j,rfl,k,a⟩ := c
  rw [t.1.lookup e,t.1.lookup k,indexValue,indexValue,obs_eq g f,obs_eq g a] at l
  obtain ⟨rfl,rfl⟩ := injective_index hd p (u _ _ _ e f) (u _ _ _ k a) (N.ext l)
  rfl
end IURevealed
