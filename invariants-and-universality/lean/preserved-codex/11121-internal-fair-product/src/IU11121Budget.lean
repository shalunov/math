import IU11121OpenMod
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
variable {D E F K M L : N V} {l h o z : V.obj}

open IU11121.Forcing (Intersection intersection cap_event)
variable (P : Data V j x b c f g)

def precision (m i : N V) := m*(i+1)*(i+1+1)
theorem prec_pos (hm : 0 < M) (i : N V) : 0 < precision M i :=
  times_pos (times_pos hm (next_pos i)) (next_pos (i+1))

def Request (V : ZFCModel.{0}) (p g m i r : V.obj) :=
  ∃ a t s d n, V.atPair p i a ∧ V.atPair g a t ∧ NatMul V.toSets m (V.succ i) s ∧
    NatMul V.toSets s (V.succ (V.succ i)) d ∧ Grid V t d n ∧ r = V.ordered (V.succ (V.succ n)) d

theorem dRequest (V : ZFCModel.{0}) (p g m i r : Nat) :
    V.D (fun z => Request V (z p) (z g) (z m) (z i) (z r)) := by
  unfold Request
  apply D.some; apply D.some; apply D.some; apply D.some; apply D.some
  apply D.both (D.atPair V (p+5) (i+5) 4)
  apply D.both (D.atPair V (g+5) 4 3)
  apply D.both (Extension.liftNatMul (Extension.tIndex V (m+5))
    (Extension.tSucc (Extension.tIndex V (i+5))) (Extension.tIndex V 2))
  apply D.both (Extension.liftNatMul (Extension.tIndex V 2)
    (Extension.tSucc (Extension.tSucc (Extension.tIndex V (i+5)))) (Extension.tIndex V 1))
  apply D.both (dGrid V 3 1 0)
  treeCode V

def requestValue (V : ZFCModel.{0}) (p g : V.obj) (m i : N V) :=
  frac (cost V g (V.app p i.val) (precision m i)+1+1) (precision m i)

include P

theorem Data.requests (mp : V.Map p V.omega b) (hm : 0 < M) :
    ∃ r z, V.Map r V.omega z ∧ ∀ i : N V, V.app r i.val = requestValue V p g M i := by
  obtain ⟨z,hz⟩ := V.cartesian V.omega V.omega
  obtain ⟨_,mg⟩ := P.ext.1
  obtain ⟨R,hR⟩ := V.relate V.omega z (push p (push g (V.env M.val)))
    (fun s => Request V (s 2) (s 3) (s 4) (s 0) (s 1)) (dRequest V 5 6 7 0 1)
  have first (i : N V) : NatMul V.toSets M.val (V.succ i.val) (M*(i+1)).val := by
    rw [← next_val]; exact mul_iff.mpr rfl
  have second (i : N V) :
      NatMul V.toSets (M*(i+1)).val (V.succ (V.succ i.val)) (precision M i).val := by
    rw [← next_val,← next_val]; exact mul_iff.mpr rfl
  have existsR (i : N V) : ∃ u, V.mem u z ∧ Request V p g M.val i.val u := by
    let d := precision M i
    let n := cost V g (V.app p i.val) d
    have l := mp.2 _ i.num
    refine ⟨frac (n+1+1) d,(hz _).mpr ⟨_,_,(n+1+1).num,d.num,rfl⟩,_,_,_,_,_,
      l.2,(mg.2 _ l.1).2,first i,second i,idx_spec (P.cut l.1) (prec_pos hm i),?_⟩
    change frac (n+1+1) d = V.ordered (V.succ (V.succ n.val)) d.val
    unfold frac
    rw [next_val,next_val]
  obtain ⟨r,m,sel⟩ := select hR (fun i hi => existsR ⟨i,hi⟩)
  refine ⟨r,z,m,?_⟩
  intro i
  have req : Request V p g M.val i.val (V.app r i.val) := sel _ i.num
  obtain ⟨a,t,s,d,n,pa,gt,k,l,grid,h⟩ := req
  rw [← map_at mp pa] at gt
  rw [← map_at mg gt] at grid
  rw [← next_val] at k
  obtain rfl := mul_iff.mp k
  rw [← next_val,← next_val] at l
  obtain rfl := mul_iff.mp l
  have eq := grid_eq (A := ⟨n,grid.1⟩) (P.cut (mp.2 _ i.num).1) (prec_pos hm i) grid
  have e : n = (cost V g (V.app p i.val) (precision M i)).val := congrArg N.val eq
  rw [h,e]
  unfold requestValue frac
  rw [next_val,next_val]
  rfl

end
end IU11121.ProductSpace

