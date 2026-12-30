import IU13BNativeRule5CompileAll
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 35000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.RankClock.Rule5.Frame.Uniform
open Scope
variable {V : ZFCModel.{0}} {P Raw k X F Nm Var Global : V.obj}

/-- X lists every upper universe and evaluator to be handled at once.
A packet is allocated once, before any choice of a pair in X. -/
structure Family (V : ZFCModel.{0}) (P Raw k X F Nm Var Global : V.obj) : Prop where
  sy : Syntax V P Raw
  ident : Identity V k
  rows : ∀ U S, V.atPair X U S → Rows V P Raw k U S F Nm Var Global

def Across (V : ZFCModel.{0}) (Var Nm Global : V.obj)
    (v : V.obj → V.obj) (D : V.obj → Prop) :=
  ∃ t, V.mem t V.omega ∧
    (∀ U g, V.Map g V.omega U → ∀ x, Read V Var Nm Global g t x ↔ x = v g) ∧
    (∀ j, V.mem j V.omega → V.atPair Var t j → D j)

/-- Postorder compiler invariant. Every emitted row keeps its meaning under
all further allocations. Its support is bounded on internal omega. -/
def Uniformly (V : ZFCModel.{0}) (Raw k X F Nm : V.obj) (T : V.obj → V.obj → Prop) (D : V.obj → Prop) :=
  ∀ e n, Program V Raw k e n → ∃ a m i, Program V Raw k a m ∧
    V.sub n m ∧ Extends V e n a ∧ V.mem i m ∧
    ∀ E l, Program V Raw k E l → Extends V a m E → ∀ U S, V.atPair X U S →
      (∀ g, V.Map g V.omega U → (V.atPair S (packet V E k i Nm) g ↔ T U g)) ∧
      ∀ j, V.mem j V.omega → V.atPair F (raw V E k i) j → D j

variable {T T' : V.obj → V.obj → Prop} {D D' : V.obj → Prop}

theorem Uniformly.change (em : Uniformly V Raw k X F Nm T D)
    (h : ∀ U S, V.atPair X U S → ∀ g, V.Map g V.omega U → (T U g ↔ T' U g))
    (b : ∀ j, V.mem j V.omega → D j → D' j) : Uniformly V Raw k X F Nm T' D' := by
  intro e n p
  obtain ⟨a,m,i,r,sub,ext,im,rd⟩ := em e n p
  refine ⟨a,m,i,r,sub,ext,im,fun E l u v U S us => ?_⟩
  obtain ⟨x,y⟩ := rd E l u v U S us
  exact ⟨fun g gm => (x g gm).trans (h _ _ us _ gm),fun j jw z => b _ jw (y j jw z)⟩

theorem many_bot (R : Family V P Raw k X F Nm Var Global) :
    Uniformly V Raw k X F Nm (fun _ _ => False) (fun _ => False) := by
  intro e n p
  have z : Row V e n (fun _ _ => False) :=
    fun _ _ => ⟨fun a => not_self V _ (p.2.2 _ _ _ a),False.elim⟩
  have h : Program V Raw k e (V.succ n) :=
    ⟨V.laws.infinity.1.2 _ p.1,p.2.1,fun _ _ _ a => succ_sub V n _ (p.2.2 _ _ _ a)⟩
  refine ⟨e,_,n,h,succ_sub V _,fun _ _ _ _ => Iff.rfl,succ_here V _,?_⟩
  intro E l u v U S us
  obtain ⟨t,f⟩ := (R.rows U S us).bot E n (root R.sy R.ident u p.1)
    (fun a j => (v _ (succ_here V n) a j).trans (z a j))
  exact ⟨fun _ m => ⟨t _ m,False.elim⟩,f⟩

theorem many_atom (R : Family V P Raw k X F Nm Var Global)
    {v w : V.obj → V.obj} (a : Across V Var Nm Global v D)
    (b : Across V Var Nm Global w D') (eq : Bool) :
    Uniformly V Raw k X F Nm (fun _ g => if eq then v g = w g else V.mem (v g) (w g))
      (fun j => D j ∨ D' j) := by
  obtain ⟨x,xw,rx,fx⟩ := a
  obtain ⟨y,yw,ry,fy⟩ := b
  intro e n p
  let i := if eq then 0 else 2
  let j := if eq then 1 else 3
  have mask : V.mem (V.pair (tag V i) (tag V j)) (masks V) := by
    unfold i j
    cases eq
    · exact (literal_masks V).2.2.1
    · exact (literal_masks V).2.1
  have ne : i ≠ j := by unfold i j; cases eq <;> decide
  have hi : i < 5 := by unfold i; cases eq <;> decide
  have hj : j < 5 := by unfold j; cases eq <;> decide
  obtain ⟨a,r,ext,row⟩ := append R.sy R.ident p (tag_nat V i) (tag_nat V j) xw yw mask
    (fun h => (ne (tag_inj h)).elim) (fun h => (small_tag hi h).elim)
    (fun h => (small_tag hj h).elim)
  refine ⟨a,_,n,r,succ_sub V n,ext,succ_here V n,?_⟩
  intro E l u z U S us
  obtain ⟨t,f⟩ := (R.rows U S us).atom E n x y eq (root R.sy R.ident u p.1)
    (fun t d => (z _ (succ_here V n) t d).trans (row t d))
  refine ⟨fun g gm => (t g gm).trans ?_,fun d dw h =>
    (f d dw h).elim (fun q => .inl (fx d dw q)) (fun q => .inr (fy d dw q))⟩
  constructor
  · rintro ⟨u,v',hu,hv,e⟩
    rwa [(rx _ _ gm _).mp hu,(ry _ _ gm _).mp hv] at e
  exact fun h => ⟨_,_,(rx _ _ gm _).mpr rfl,(ry _ _ gm _).mpr rfl,h⟩

theorem many_imp (R : Family V P Raw k X F Nm Var Global)
    (a : Uniformly V Raw k X F Nm T D) (b : Uniformly V Raw k X F Nm T' D') :
    Uniformly V Raw k X F Nm (fun U g => T U g → T' U g) (fun j => D j ∨ D' j) := by
  intro e n p
  obtain ⟨A,m,i,am,nm,ea,im,ra⟩ := a e n p
  obtain ⟨B,u,j,bu,mu,ab,ju,rb⟩ := b A m am
  have iu := mu _ im
  obtain ⟨C,c,bc,row⟩ := append R.sy R.ident bu (tag_nat V 5) (tag_nat V 6)
    (V.omega_ord.1 _ bu.1 _ iu) (V.omega_ord.1 _ bu.1 _ ju) (literal_masks V).2.2.2.1
    (fun eq => (absurd (tag_inj eq) (by decide))) (fun _ => iu) (fun _ => ju)
  refine ⟨C,_,u,c,fun _ z => succ_sub V _ _ (mu _ (nm _ z)),
    extend_twice nm ea (extend_twice mu ab bc),succ_here V _,?_⟩
  intro E l g x U S us
  obtain ⟨t,f⟩ := (R.rows U S us).imp E u i j (root R.sy R.ident g bu.1)
    (fun s d => (x _ (succ_here V u) s d).trans (row s d))
  have be := extend_twice (succ_sub V _) bc x
  obtain ⟨t1,f1⟩ := ra E l g (extend_twice mu ab be) U S us
  obtain ⟨t2,f2⟩ := rb E l g be U S us
  exact ⟨fun _ gm => (t _ gm).trans (imp_congr (t1 _ gm) (t2 _ gm)),fun d dw h =>
    (f d dw h).elim (fun q => .inl (f1 d dw q)) (fun q => .inr (f2 d dw q))⟩

theorem many_all (R : Family V P Raw k X F Nm Var Global)
    (a : Uniformly V Raw k X F Nm T D) :
    Uniformly V Raw k X F Nm
      (fun U g => ∀ x, V.mem x U → ∃ f, V.Map f V.omega U ∧ Shift V g f x ∧ T U f)
      (fun j => D (V.succ j)) := by
  intro e n p
  obtain ⟨A,m,i,am,nm,ea,im,ra⟩ := a e n p
  have iw := V.omega_ord.1 _ am.1 _ im
  obtain ⟨B,c,ab,row⟩ := append R.sy R.ident am (tag_nat V 7) (tag_nat V 7)
    iw iw (literal_masks V).2.2.2.2 (fun _ => rfl) (fun _ => im) (fun _ => im)
  refine ⟨B,_,m,c,fun _ z => succ_sub V _ _ (nm _ z),extend_twice nm ea ab,succ_here V _,?_⟩
  intro E l g x U S us
  obtain ⟨t,f⟩ := (R.rows U S us).all E m i (root R.sy R.ident g am.1)
    (fun s d => (x _ (succ_here V m) s d).trans (row s d))
  obtain ⟨t1,f1⟩ := ra E l g (extend_twice (succ_sub V _) ab x) U S us
  refine ⟨fun _ gm => (t _ gm).trans ?_,fun d dw h => f1 _ (V.laws.infinity.1.2 _ dw) (f d dw h)⟩
  exact forall_congr' (fun _ => imp_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun fm => and_congr_right fun _ => t1 _ fm)


end IU13B1.RankClock.Rule5.Frame.Uniform
