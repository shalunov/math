import IU13BNativeRule5RegisterFramePrefix
import IU13BNativeRule5RegisterFrameInacc
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.RankClock.Rule5
namespace Frame
variable {V : ZFCModel.{0}} {P Raw k U S F Nm Var Global q : V.obj}

/-- A raw root and its frozen packet, evaluated at every assignment in U.
The same root works before the actual same-history h is selected. -/
def Compiled (V : ZFCModel.{0}) (Raw U S F Nm q p : V.obj) (T : V.obj → Prop) :=
  (∃ c, V.mem c Raw ∧ p = V.ordered c Nm ∧
    ∀ j, V.mem j V.omega → V.atPair F c j → V.mem j q) ∧
  ∀ h, V.Map h V.omega U → (V.atPair S p h ↔ T h)

theorem finish (R : Rows V P Raw k U S F Nm Var Global) {T D : V.obj → Prop}
    (a : Emits V Raw k U S F Nm T D)
    (d : ∀ j, V.mem j V.omega → D j → V.mem j q) :
    ∃ p, Compiled V Raw U S F Nm q p T := by
  obtain ⟨e,z⟩ := blank R.sy R.ident
  obtain ⟨b,m,i,p,_,_,im,r⟩ := a _ _ z
  obtain ⟨t,f⟩ := r b m p (fun _ _ _ _ => Iff.rfl)
  exact ⟨_,⟨_,root R.sy R.ident p (V.omega_ord.1 _ p.1 _ im),rfl,
    fun j jw h => d _ jw (f j jw h)⟩,t⟩

theorem compile_tests {θ W β δ τ : V.obj}
    (o : V.Ordinal θ) (w : levels V θ W) (bt : V.mem (V.succ β) (V.succ θ))
    (db : V.mem δ β)
    (R : Rows V P Raw k (V.app W (V.succ β)) S F Nm Var Global)
    (vars : Variables V Var Nm Global) (qw : V.mem q V.omega)
    (d : Constant V Var Nm Global δ) (t : Constant V Var Nm Global τ) :
    let H := V.app W (V.succ β)
    let L := V.app W β
    ∃ p b a,
      Compiled V Raw H S F Nm q p
        (fun _ => ∀ r, sharpClassSat V.mem (fun y => V.mem y H) r nativeLargestFormula) ∧
      Compiled V Raw H S F Nm q b
        (fun g => V.mem δ L ∧ V.mem τ L ∧ ∀ i, V.mem i q → V.mem (V.app g i) L) ∧
      Compiled V Raw H S F Nm q a (fun _ => RankInaccessibleAt V H δ) := by
  intro H L
  have largest := emit_constant_formula R vars nativeLargestFormula d
  have inside := emit_inside o w bt R vars qw d t
  obtain ⟨φ,hφ⟩ := native_rank_inaccessible_code 0
  have inacc := emit_constant_formula R vars φ d
  have du := w.ordinals o bt δ (succ_sub V _ _ db)
  have sem := hφ V H (w.trans o bt) (V.env δ) (fun _ => du)
  have close : ∀ j, V.mem j V.omega → False → V.mem j q := fun _ _ h => h.elim
  obtain ⟨p,pp,tp⟩ := finish R largest close
  obtain ⟨b,pb⟩ := finish R inside (fun _ _ h => h)
  obtain ⟨a,pa,ta⟩ := finish R inacc close
  exact ⟨p,b,a,⟨pp,fun g gm => (tp g gm).trans
    ⟨fun _ => native_largest_formula_realized o w bt,fun h => h _⟩⟩,
    pb,pa,fun g gm => (ta g gm).trans sem⟩

theorem Compiled.in_language {Names Codes Free C Base τ p : V.obj} {T : V.obj → Prop}
    (h : Compiled V Raw U S F Nm q p T)
    (prod : V.Product Raw Names Codes) (nm : V.mem Nm Names)
    (scope : ∀ j x, V.atPair Nm j x → V.mem x Base ∨ x = τ)
    (lift : ∀ c m, V.mem c Raw → V.mem m Names → ∀ i,
      V.atPair Free (V.ordered c m) i ↔ V.mem i V.omega ∧ V.atPair F c i)
    (lang : ∀ c, V.mem c C ↔
      (V.mem c Codes ∧ ordinaryFrozenLanguagePair V Base τ c) ∧ Rule5FreeInPrefix V Free c q) :
    V.mem p C ∧ Rule5FreeInPrefix V Free p q := by
  obtain ⟨⟨c,cr,rfl,f⟩,_⟩ := h
  have free : Rule5FreeInPrefix V Free (V.ordered c Nm) q := by
    intro i hi
    obtain ⟨iw,ci⟩ := (lift _ _ cr nm i).mp hi
    exact f _ iw ci
  exact ⟨(lang _).mpr ⟨⟨(prod _).mpr ⟨_,_,cr,nm,rfl⟩,_,_,rfl,scope⟩,free⟩,free⟩

def register (V : ZFCModel.{0}) (q p : V.obj) := V.singleton (V.ordered q p)
theorem registered (V : ZFCModel.{0}) (q p : V.obj) : V.atPair (register V q p) q p :=
  (V.laws.pair_spec _ _ _).mpr (.inl rfl)
theorem registered_iff {p i x : V.obj} :
    V.atPair (register V q p) i x ↔ i = q ∧ x = p := by
  constructor
  · intro h
    exact ordered_inj (M := V) (((V.laws.pair_spec _ _ _).mp h).elim id id)
  · rintro ⟨rfl,rfl⟩
    exact registered V _ _

end Frame
open _root_.IU13B1.RankClock.Rule5.Frame
variable {V : ZFCModel.{0}}

/-- The actual Lq row on the selected history. For any pre-existing
registries only the three row inclusions remain. The new singleton
registries are also exhibited as internal sets for this particular q.
All three tests refer to the upper S and h. -/
theorem register_frame
    {θ W β δ τ P Raw k S F Nm Var Global q Names Codes Free Base L C : V.obj}
    (o : V.Ordinal θ) (w : levels V θ W) (bt : V.mem (V.succ β) (V.succ θ))
    (db : V.mem δ β)
    (R : Rows V P Raw k (V.app W (V.succ β)) S F Nm Var Global)
    (vars : Variables V Var Nm Global) (qw : V.mem q V.omega)
    (d : Constant V Var Nm Global δ) (t : Constant V Var Nm Global τ)
    (prod : V.Product Raw Names Codes) (nm : V.mem Nm Names)
    (scope : ∀ j x, V.atPair Nm j x → V.mem x Base ∨ x = τ)
    (lift : ∀ c m, V.mem c Raw → V.mem m Names → ∀ i,
      V.atPair Free (V.ordered c m) i ↔ V.mem i V.omega ∧ V.atPair F c i)
    (full : ∀ p, V.mem p L ↔ V.mem p Codes ∧ ordinaryFrozenLanguagePair V Base τ p)
    (cut : ∀ p, V.mem p C ↔ V.mem p L ∧ Rule5FreeInPrefix V Free p q) :
    let U := V.app W (V.succ β)
    let Low := V.app W β
    ∃ p b a, V.mem p C ∧ V.mem b C ∧ V.mem a C ∧
      ∀ h, V.Map h V.omega U →
        FrameReads V Free q C S h (register V q p) (register V q b) (register V q a) U Low δ τ ∧
        ∀ Largest Inside Inacc,
          V.atPair Largest q p → V.atPair Inside q b → V.atPair Inacc q a →
          FrameReads V Free q C S h Largest Inside Inacc U Low δ τ := by
  intro U Low
  obtain ⟨p,b,a,pl,bi,ai⟩ := compile_tests o w bt db R vars qw d t
  have lang (x : V.obj) := (cut x).trans (and_congr (full x) Iff.rfl)
  obtain ⟨pc,pf⟩ := pl.in_language prod nm scope lift lang
  obtain ⟨bc,bf⟩ := bi.in_language prod nm scope lift lang
  obtain ⟨ac,af⟩ := ai.in_language prod nm scope lift lang
  refine ⟨p,b,a,pc,bc,ac,?_⟩
  intro h hm
  have read (l i r : V.obj) (lp : V.atPair l q p) (ib : V.atPair i q b) (ra : V.atPair r q a) :
      FrameReads V Free q C S h l i r U Low δ τ :=
    ⟨⟨p,lp,pc,pf,pl.2 _ hm⟩,⟨b,ib,bc,bf,bi.2 _ hm⟩,a,ra,ac,af,ai.2 _ hm⟩
  exact ⟨read _ _ _ (registered V q p) (registered V q b) (registered V q a),read⟩

end IU13B1.RankClock.Rule5
