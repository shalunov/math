import IU11122ChargeExchange

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

variable {δ α γ ξ : V.obj}

def fee (V : ZFCModel.{0}) (e u v : V.obj) := V.app e (V.ordered u v)

def Entry (V : ZFCModel.{0}) (e u v x : V.obj) := V.atPair e (V.ordered u v) x

theorem dEntry (V : ZFCModel.{0}) (e u v x : Nat) :
    V.D (fun z => Entry V (z e) (z u) (z v) (z x)) := by
  unfold Entry
  repeat' first | apply liftatPair | apply tOrdered | apply tIndex

def FeeTable (V : ZFCModel.{0}) (c δ e : V.obj) :=
  ∃ W T, V.Product c δ W ∧ (∀ z, V.mem z T ↔ Cut V.toSets z) ∧ V.Map e W T

theorem dFeeTable (V : ZFCModel.{0}) (c δ e : Nat) :
    V.D (fun z => FeeTable V (z c) (z δ) (z e)) := by
  unfold FeeTable
  repeat' first | apply D.product | apply D.graph | apply dCut | apply D.some | apply D.every | apply D.both | apply D.atom | apply D.iff

theorem FeeTable.entry (ft : FeeTable V c δ e) (mu : V.mem u c) (mv : V.mem v δ) :
    Entry V e u v (fee V e u v) := by
  obtain ⟨_,_,p,_,m⟩ := ft
  exact (m.2 _ ((p _).mpr ⟨u,v,mu,mv,rfl⟩)).2

theorem FeeTable.cut (ft : FeeTable V c δ e) (mu : V.mem u c) (mv : V.mem v δ) :
    Cut V.toSets (fee V e u v) := by
  obtain ⟨_,_,p,t,m⟩ := ft
  exact (t _).mp (m.2 _ ((p _).mpr ⟨u,v,mu,mv,rfl⟩)).1

theorem FeeTable.eq (ft : FeeTable V c δ e) (m : Entry V e u v x) :
    fee V e u v = x := by
  obtain ⟨_,_,_,_,me⟩ := ft
  exact map_at me m

def InverseTable (V : ZFCModel.{0}) (c δ e f : V.obj) :=
  ∀ u v x, V.mem u c → V.mem v δ → Entry V e u v x → Entry V f v u x

theorem dInverseTable (V : ZFCModel.{0}) (c δ e f : Nat) :
    V.D (fun z => InverseTable V (z c) (z δ) (z e) (z f)) := by
  unfold InverseTable
  repeat' first | apply dEntry | apply D.every | apply D.atom | apply D.imp

theorem InverseTable.eq (tr : InverseTable V c δ e f)
    (te : FeeTable V c δ e) (tf : FeeTable V δ c f)
    (mu : V.mem u c) (mv : V.mem v δ) : fee V f v u = fee V e u v :=
  tf.eq (tr u v _ mu mv (te.entry mu mv))

theorem InverseTable.symm (tr : InverseTable V c δ e f)
    (te : FeeTable V c δ e) (tf : FeeTable V δ c f) : InverseTable V δ c f e := by
  intro v u x mv mu entry
  rw [← tf.eq entry,tr.eq te tf mu mv]
  exact te.entry mu mv

theorem transpose_table (te : FeeTable V c δ e) :
    ∃ f, FeeTable V δ c f ∧ InverseTable V c δ e f := by
  obtain ⟨A,pr⟩ := V.cartesian δ c
  obtain ⟨B,cut⟩ := all_cuts V
  obtain ⟨r,rel⟩ := V.relate A B (V.env e)
    (fun z => ∃ v u, z 0 = V.ordered v u ∧ Entry V (z 2) u v (z 1))
    (by repeat' first | apply dEntry | apply D.orderedEq | apply D.both | apply D.some)
  change V.Rel A B r (fun i x => ∃ v u, i=V.ordered v u ∧ Entry V e u v x) at rel
  obtain ⟨f,mf,sel⟩ := select rel (by
    intro i mi
    obtain ⟨v,u,mv,mu,rfl⟩ := (pr _).mp mi
    exact ⟨_,(cut _).mpr (te.cut mu mv),v,u,rfl,te.entry mu mv⟩)
  refine ⟨f,⟨A,B,pr,cut,mf⟩,?_⟩
  intro u v x mu mv h
  have mi := (pr _).mpr ⟨v,u,mv,mu,rfl⟩
  obtain ⟨v',u',eq,edge⟩ := sel _ mi
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
  rw [← te.eq h,te.eq edge]
  exact (mf.2 _ mi).2

end
end IU11122
