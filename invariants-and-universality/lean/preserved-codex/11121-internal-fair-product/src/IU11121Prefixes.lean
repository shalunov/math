import IU11121Charge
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

def GoodPrefix (V : ZFCModel.{0}) (b w p g m l d u n : V.obj) :=
  ∃ k t a s z i j, k = V.succ n ∧ V.mem t b ∧ Joined V w k t ∧ V.atPair p n a ∧
    V.atPair g t s ∧ V.atPair g a z ∧ Grid V s l i ∧ Grid V z l j ∧ Charge V m l k i j d u

theorem dGood (V : ZFCModel.{0}) (b w p g m l d u n : Nat) :
    V.D (fun e => GoodPrefix V (e b) (e w) (e p) (e g) (e m) (e l) (e d) (e u) (e n)) := by
  unfold GoodPrefix Joined
  repeat' first | apply dGrid | apply dCharge | apply D.atom | apply D.atPair | apply D.succEq |
    apply D.iff | apply D.both | apply D.some | apply D.every

def BoundAt (V : ZFCModel.{0}) (b w p g : V.obj) (m l n : N V) :=
  ∃ t, V.mem t b ∧ Joined V w (V.succ n.val) t ∧
    Budget m l (n+1) (cost V g t l) (cost V g (V.app p n.val) l)

def CloseCovers (V : ZFCModel.{0}) (g p w : V.obj) (m : N V) :=
  ∀ i : N V, V.sub (V.app p i.val) (V.app w i.val) ∧
    ∀ l : N V, 0 < l → cost V g (V.app w i.val) l * precision m i ≤
      (cost V g (V.app p i.val) l+1)*precision m i + (1+1)*l

include P

theorem Data.good_iff (mp : V.Map p V.omega b) (hl : 0 < L) (n : N V) :
    GoodPrefix V b w p g M.val L.val (debit V).val (1+1 : N V).val n.val ↔ BoundAt V b w p g M L n := by
  obtain ⟨_,mg⟩ := P.ext.1
  constructor
  · rintro ⟨k,t,a,s,z,i,j,rfl,tb,h,pa,gs,gz,si,zj,q⟩
    rw [← map_at mp pa] at gz
    rw [← map_at mg gs] at si
    rw [← map_at mg gz] at zj
    have ei : i = (cost V g t L).val := congrArg N.val
      (grid_eq (A := ⟨i,si.1⟩) (P.cut tb) hl si)
    have ej : j = (cost V g (V.app p n.val) L).val := congrArg N.val
      (grid_eq (A := ⟨j,zj.1⟩) (P.cut (mp.2 _ n.num).1) hl zj)
    rw [ei,ej,← next_val] at q
    exact ⟨t,tb,h,charge_iff.mp q⟩
  · rintro ⟨t,tb,h,s⟩
    have v := mp.2 _ n.num
    refine ⟨_,t,_,_,_,_,_,rfl,tb,h,v.2,(mg.2 _ tb).2,(mg.2 _ v.1).2,
      idx_spec (P.cut tb) hl,idx_spec (P.cut v.1) hl,?_⟩
    rw [← next_val]
    exact charge_iff.mpr s

theorem Data.advance (mp : V.Map p V.omega b) (ip : Inc V.toSets p)
    (mw : V.Map w V.omega b) (h : CloseCovers V g p w M)
    (hm : 0 < M) (hl : 0 < L) (n : N V)
    (prev : BoundAt V b w p g M L n) : BoundAt V b w p g M L (n+1) := by
  obtain ⟨t,tb,jt,s⟩ := prev
  obtain ⟨u,un⟩ := union_set V t (V.app w (n+1).val)
  have wb := (mw.2 _ (n+1).num).1
  have ub := P.cup tb wb un
  have jt' : Joined V w (n+1).val t := by rwa [next_val]
  have st : V.sub (V.app p n.val) t := by
    intro z hz
    exact ((joined_iff (V := V) mw (V.laws.infinity.1.2 _ n.num)).mp jt z).mpr
      ⟨_,(V.mem_succ _ _).mpr (.inr rfl),(h n).1 _ hz⟩
  have sw : V.sub (V.app p n.val) (V.app w (n+1).val) :=
    join_sub (V := V) (show V.sub (V.app p n.val) (V.app p (n+1).val) from by rw [next_val]; exact ip _ n.num)
      (h (n+1)).1
  have mod := P.submod tb wb ub (mp.2 _ n.num).1 (fun z => (un z).mp) st sw hl
  exact ⟨u,ub,joined_succ (V := V) mw (n+1).num jt' un,budget_step hm s mod ((h (n+1)).2 L hl)⟩

theorem Data.all_prefixes (mp : V.Map p V.omega b) (ip : Inc V.toSets p)
    (mw : V.Map w V.omega b) (h : CloseCovers V g p w M)
    (hm : 0 < M) (hl : 0 < L) (n : N V) : BoundAt V b w p g M L n := by
  let env := push b (push w (push p (push g (push M.val (push L.val
    (push (debit V).val (V.env (1+1 : N V).val)))))))
  have ind := V.induct env (fun z =>
    GoodPrefix V (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 0)) (dGood V 1 2 3 4 5 6 7 8 0)
  have conv := P.good_iff (M := M) (w := w) mp hl
  apply (conv n).mp
  refine ind ?_ ?_ n.val n.num
  · exact (conv 0).mpr ⟨_,(mw.2 _ (0 : N V).num).1,joined_first (V := V) mw,budget_first hm ((h 0).2 L hl)⟩
  · intro i hi prev
    let k : N V := ⟨i,hi⟩
    have g' := (conv (k+1)).mpr (P.advance mp ip mw h hm hl k ((conv k).mp prev))
    rw [next_val k] at g'
    exact g'

end
end IU11121.ProductSpace

