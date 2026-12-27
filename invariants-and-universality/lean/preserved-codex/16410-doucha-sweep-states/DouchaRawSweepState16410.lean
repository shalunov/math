import DouchaInternalSweepHistory16410

/-! Literal first-order representation of each sweep state, including
the very same radius code and the actual tree/local laws. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 41000000
set_option maxRecDepth 16000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def RawSameFactorRow (M : ZFCModel.{0})
    (L R d e omega z l r costs i : M.obj) : Prop :=
  ∃ x y ab a b, M.atPair l i x ∧ M.atPair r i y ∧ M.atPair costs i ab ∧
    ab = M.ordered a b ∧ IsRadius M omega z a b ∧
    ((M.mem x L ∧ M.mem y L ∧ CutTest M d x y a b) ∨
     (M.mem x R ∧ M.mem y R ∧ CutTest M e x y a b))

theorem dRawSameFactorRow (M : ZFCModel.{0}) (L R d e omega z l r costs i : Nat) :
    M.D (fun s => RawSameFactorRow M (s L) (s R) (s d) (s e) (s omega) (s z)
      (s l) (s r) (s costs) (s i)) := by
  unfold RawSameFactorRow
  repeat first | apply dCutTest | apply dIsRadius | apply D.atPair | apply D.orderedEq |
    apply D.atom | apply D.some | apply D.both | apply D.either

def RawMultipliableTape (M : ZFCModel.{0}) (L R d e omega z n l r costs : M.obj) : Prop :=
  ∀ i, M.mem i n → RawSameFactorRow M L R d e omega z l r costs i

theorem dRawMultipliableTape (M : ZFCModel.{0}) (L R d e omega z n l r costs : Nat) :
    M.D (fun s => RawMultipliableTape M (s L) (s R) (s d) (s e) (s omega) (s z)
      (s n) (s l) (s r) (s costs)) := by
  unfold RawMultipliableTape
  exact D.every ((D.atom M 0 (n+1)).imp
    (dRawSameFactorRow M (L+1) (R+1) (d+1) (e+1) (omega+1) (z+1) (l+1) (r+1) (costs+1) 0))

theorem raw_multipliable_tape_iff {L R U : GroupCode M} {d e n l r costs Q : M.obj}
    (WL : M.Map l n U.carrier) (WR : M.Map r n U.carrier) (E : M.Map costs n Q) :
    RawMultipliableTape M L.carrier R.carrier d e M.omega M.empty n l r costs ↔
      MultipliableTape M L R d e n l r costs := by
  constructor
  · intro H i hi
    obtain ⟨x,y,ab,a,b,lx,ry,cb,eq,rad,hit⟩ := H i hi
    let q := actual_radius rad
    have xEq := map_at WL lx
    have yEq := map_at WR ry
    have ce := (map_at E cb).trans eq
    rcases hit with ⟨hx,hy,c⟩|⟨hx,hy,c⟩
    · exact .inl ⟨q,ce,xEq ▸ hx,yEq ▸ hy,(cut_test_iff q d _ _).mp (xEq ▸ yEq ▸ c)⟩
    · exact .inr ⟨q,ce,xEq ▸ hx,yEq ▸ hy,(cut_test_iff q e _ _).mp (xEq ▸ yEq ▸ c)⟩
  · intro H i hi
    rcases H i hi with ⟨q,eq,x,y,hit⟩|⟨q,eq,x,y,hit⟩
    · exact ⟨_,_,_,q.num,q.den,(WL.2 _ hi).2,(WR.2 _ hi).2,(E.2 _ hi).2,eq,
        radius_valid q,.inl ⟨x,y,(cut_test_iff q d _ _).mpr hit⟩⟩
    · exact ⟨_,_,_,q.num,q.den,(WL.2 _ hi).2,(WR.2 _ hi).2,(E.2 _ hi).2,eq,
        radius_valid q,.inr ⟨x,y,(cut_test_iff q e _ _).mpr hit⟩⟩

def RawSlimStepState (M : ZFCModel.{0})
    (B L R A mul id omega z d e n top flags costs N space parent depth paths lo hi x y l r p q val : M.obj) : Prop :=
  M.Map l n A ∧ M.Map r n A ∧ RawScan M A mul id z n top l p ∧ RawScan M A mul id z n top r q ∧
  RawEvalTree M omega z B mul n q N space parent depth paths lo hi val ∧
  RawLocalLaw M B L R n top r flags z N depth paths lo hi ∧
  RawMultipliableTape M L R d e omega z n l r costs ∧ M.atPair p n x ∧ M.atPair q n y

theorem dRawSlimStepState (M : ZFCModel.{0})
    (B L R A mul id omega z d e n top flags costs N space parent depth paths lo hi x y l r p q val : Nat) :
    M.D (fun s => RawSlimStepState M (s B) (s L) (s R) (s A) (s mul) (s id) (s omega) (s z)
      (s d) (s e) (s n) (s top) (s flags) (s costs) (s N) (s space) (s parent) (s depth) (s paths)
      (s lo) (s hi) (s x) (s y) (s l) (s r) (s p) (s q) (s val)) := by
  unfold RawSlimStepState
  exact (D.graph M l n A).both ((D.graph M r n A).both ((dRawScan M A mul id z n top l p).both
    ((dRawScan M A mul id z n top r q).both ((dRawEvalTree M omega z B mul n q N space parent depth paths lo hi val).both
    ((dRawLocalLaw M B L R n top r flags z N depth paths lo hi).both
    ((dRawMultipliableTape M L R d e omega z n l r costs).both
    ((D.atPair M p n x).both (D.atPair M q n y))))))))

theorem raw_slim_state_iff {B L R U : GroupCode M}
    {d e n top flags costs Q N space parent depth paths lo hi x y l r p q val : M.obj}
    (hn : M.mem n M.omega) (eq : top = M.succ n) (F : M.Map flags n M.two) (E : M.Map costs n Q)
    (base : M.sub B.carrier U.carrier) :
    RawSlimStepState M B.carrier L.carrier R.carrier U.carrier U.mul U.id M.omega M.empty
      d e n top flags costs N space parent depth paths lo hi x y l r p q val ↔
      SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x y l r p q val := by
  subst top
  constructor
  · rintro ⟨Lw,Rw,Pl,Pr,Tr,Bl,Pa,px,qy⟩
    have P := (raw_scan_iff U hn Lw rfl).mp Pl
    have S := (raw_scan_iff U hn Rw rfl).mp Pr
    have T := (raw_eval_tree_iff U S base).mp Tr
    exact ⟨Lw,Rw,P,S,T,(raw_local_law_iff U hn Rw F T).mp Bl,
      (raw_multipliable_tape_iff Lw Rw E).mp Pa,map_at P.map px,map_at S.map qy⟩
  · intro H
    have nn : M.mem n (M.succ n) := (M.mem_succ _ _).mpr (.inr rfl)
    exact ⟨H.leftWord,H.rightWord,(raw_scan_iff U hn H.leftWord rfl).mpr H.leftScan,
      (raw_scan_iff U hn H.rightWord rfl).mpr H.rightScan,(raw_eval_tree_iff U H.rightScan base).mpr H.tree,
      (raw_local_law_iff U hn H.rightWord F H.tree).mpr H.balance,
      (raw_multipliable_tape_iff H.leftWord H.rightWord E).mpr H.paired,
      H.leftValue ▸ (H.leftScan.map.2 _ nn).2,H.rightValue ▸ (H.rightScan.map.2 _ nn).2⟩

end IU16410.DouchaMixed

