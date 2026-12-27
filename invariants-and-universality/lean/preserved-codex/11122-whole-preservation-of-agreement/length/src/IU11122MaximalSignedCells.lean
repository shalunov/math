import IU11122MaximalCellGrammar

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

def MarkCell (V : ZFCModel.{0}) (b d t l r : V.obj) :=
  ∃ n i, t = V.ordered n i ∧ RawBoxCell V b d n i l r

theorem dMarkCell (V : ZFCModel.{0}) (b d t l r : Nat) :
    V.D (fun z => MarkCell V (z b) (z d) (z t) (z l) (z r)) := by
  unfold MarkCell
  repeat' first | apply dRawBoxCell | apply D.some | apply D.both | apply D.orderedEq

theorem maximal_cover (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (op : OpenOnLine V S u) (hb : 0 < B)
    (sx : V.mem x S) (mx : V.mem x u) (band : BoxBand B x) (dy : Dyadic V d) :
    ∃ t l r, MaximalMark V S u B.val d t ∧ MarkCell V B.val d t l r ∧ HalfHit V l r x := by
  obtain ⟨s,read⟩ := V.cut V.omega (push S (push u (push B.val (push d (V.env x)))))
    (fun z => EligibleLevel V (z 1) (z 2) (z 3) (z 4) (z 5) (z 0))
    (dEligibleLevel V 1 2 3 4 5 0)
  obtain ⟨n,i,lt,l,r,tl,tr,hit,inside⟩ := box_refinement hs op hb sx mx band dy
  have init : V.mem n.val s := (read _).mpr ⟨n.num,i.val,l,r,
    (raw_box_cell_iff dy).mpr ⟨lt,tl,tr⟩,hit,inside⟩
  obtain ⟨j,mj,least⟩ := V.laws.foundation _ (nonempty_set init)
  obtain ⟨jn,a,p,q,cell,hx,sub⟩ := (read _).mp mj
  exact ⟨V.ordered j a,p,q,⟨j,a,p,q,x,rfl,cell,sub,sx,hx,fun k kj elig =>
    least k kj ((read k).mpr ⟨V.omega_ord.1 j jn k kj,elig⟩)⟩,
    ⟨j,a,rfl,cell⟩,hx⟩

theorem maximal_data (dy : Dyadic V d) (mx : MaximalMark V S u B.val d t)
    (cell : MarkCell V B.val d t l r) :
    ∃ n i : N V, t = V.ordered n.val i.val ∧ BoxCell B (dy.width n) i l r ∧
      CellInside V S u l r ∧
      ∃ y, V.mem y S ∧ HalfHit V l r y ∧ ∀ k, V.mem k n.val → ¬ EligibleLevel V S u B.val d y k := by
  obtain ⟨n,i,p,q,y,eq,h,sub,sy,hit,low⟩ := mx
  obtain ⟨n',i',eq',h'⟩ := cell
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (eq.symm.trans eq')
  let k : N V := ⟨n,h.1⟩
  let a : N V := ⟨i,h.2.1⟩
  have left := (raw_box_cell_iff (B := B) (K := k) (A := a) dy).mp h
  have right := (raw_box_cell_iff (B := B) (K := k) (A := a) dy).mp h'
  obtain rfl := tick_unique left.2.1 right.2.1
  obtain rfl := tick_unique left.2.2 right.2.2
  exact ⟨k,a,eq,left,sub,y,sy,hit,low⟩

theorem maximal_unique (hs : ∀ z, V.mem z S ↔ SignedCut V z) (dy : Dyadic V d)
    (mx : MaximalMark V S u B.val d t) (mx' : MaximalMark V S u B.val d s)
    (cell : MarkCell V B.val d t l r) (cell' : MarkCell V B.val d s p q)
    (sy : V.mem y S) (hy : HalfHit V l r y) (hy' : HalfHit V p q y) : t=s := by
  obtain ⟨n,i,tag,a,sub,x,sx,hx,low⟩ := maximal_data dy mx cell
  obtain ⟨n',i',tag',a',sub',x',sx',hx',low'⟩ := maximal_data dy mx' cell'
  have cy := (hs _).mp sy
  rcases lt_trichotomy n n' with lt|eq|gt
  · obtain ⟨k,mul⟩ := mesh_multiple dy lt.le
    have hit := nested_meeting cy (dy.pos n) (dy.pos n') mul a a' hy hy' ((hs _).mp sx') hx'
    exact (low' _ (N.lt.mp lt) ⟨i.val,l,r,(raw_box_cell_iff dy).mpr a,hit,sub⟩).elim
  · subst n'
    have e := equal_cell_indices cy (dy.pos n) a a' hy hy'
    rw [tag,tag',e]
  obtain ⟨k,mul⟩ := mesh_multiple dy gt.le
  have hit := nested_meeting cy (dy.pos n') (dy.pos n) mul a' a hy' hy ((hs _).mp sx) hx
  exact (low _ (N.lt.mp gt) ⟨i'.val,p,q,(raw_box_cell_iff dy).mpr a',hit,sub'⟩).elim

end
end IU11122
