import TapeShorten16410

/-! The minimum is obtained by foundation on a separated subset of
the internal omega, not by external induction over lengths. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 52000000
set_option maxRecDepth 15000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {L R U : GroupCode M}
variable {Q d e x y n : M.obj} {bound : Radius M}

def RawAdmits (M : ZFCModel.{0}) (L R U mul id o z one Q d e x y n a b : M.obj) : Prop :=
  ∃ l r c u m j k i, M.Map l n U ∧ M.Map r n U ∧ M.Map c n Q ∧
    RawWordValue M U mul id z l n x ∧ RawWordValue M U mul id z r n y ∧
    RawMultipliableTape M L R d e o z n l r c ∧ TapeCode M o z one Q n m c u ∧
    M.atPair u n i ∧ i = M.ordered j k ∧ IsRadius M o z j k ∧
    Compare M j k a b ∧ ¬ Compare M a b j k

theorem dRawAdmits (M : ZFCModel.{0}) (L R U mul id o z one Q d e x y n a b : Nat) :
    M.D (fun s => RawAdmits M (s L) (s R) (s U) (s mul) (s id) (s o) (s z) (s one)
      (s Q) (s d) (s e) (s x) (s y) (s n) (s a) (s b)) := by
  unfold RawAdmits
  repeat first | apply dRawWordValue | apply dRawMultipliableTape | apply dTapeCode |
    apply dIsRadius | apply dCompare | apply D.graph | apply D.atPair | apply D.orderedEq |
    apply D.both | apply D.some | apply D.neg

theorem raw_admits_iff (hn : M.mem n M.omega) :
    RawAdmits M L.carrier R.carrier U.carrier U.mul U.id M.omega M.empty M.one
      Q d e x y n bound.num bound.den ↔ Admits L R U Q d e x y n bound := by
  have top := (M.mem_succ n n).mpr (.inr rfl)
  constructor
  · rintro ⟨l,r,c,u,m,j,k,i,W,V,C,lx,ry,pair,t,hit,eq,h,le,no⟩
    obtain ⟨p,P,px⟩ := (raw_word_value U hn W).mp lx
    obtain ⟨q,S,qy⟩ := (raw_word_value U hn V).mp ry
    have tape := (tape_code_iff hn C t.1).mp t
    let a := actual_radius h
    exact ⟨l,r,c,p,q,u,⟨W,V,C,(raw_multipliable_tape_iff W V C).mp pair,P,S,
      map_at P.map px,map_at S.map qy,tape⟩,a,(map_at tape.graph hit).trans eq,
      (compare_iff a bound).mp le,fun bad => no ((compare_iff bound a).mpr bad)⟩
  rintro ⟨l,r,c,p,q,u,H,a,eq,le,no⟩
  exact ⟨l,r,c,u,_,a.num,a.den,_,H.left,H.right,H.cost,
    (raw_word_value U hn H.left).mpr ⟨p,H.scanL,H.totalL ▸ (H.scanL.map.2 _ top).2⟩,
    (raw_word_value U hn H.right).mpr ⟨q,H.scanR,H.totalR ▸ (H.scanR.map.2 _ top).2⟩,
    (raw_multipliable_tape_iff H.left H.right H.cost).mpr H.paired,
    (tape_code_iff hn H.cost rfl).mpr H.tape,(H.tape.graph.2 _ top).2,eq,radius_valid a,
    (compare_iff a bound).mpr le,fun bad => no ((compare_iff bound a).mp bad)⟩

theorem min_tape_length (hn : M.mem n M.omega) (A : Admits L R U Q d e x y n bound) :
    ∃ m, M.mem m M.omega ∧ Admits L R U Q d e x y m bound ∧
      ∀ j, M.mem j m → ¬Admits L R U Q d e x y j bound := by
  let env := push L.carrier (push R.carrier (push U.carrier (push U.mul (push U.id
    (push M.omega (push M.empty (push M.one (push Q (push d (push e (push x (push y
    (push bound.num (M.env bound.den))))))))))))))
  obtain ⟨X,k⟩ := M.cut M.omega env (fun s => RawAdmits M (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7)
    (s 8) (s 9) (s 10) (s 11) (s 12) (s 13) (s 0) (s 14) (s 15))
    (dRawAdmits M 1 2 3 4 5 6 7 8 9 10 11 12 13 0 14 15)
  have read (j) : M.mem j X ↔ M.mem j M.omega ∧ Admits L R U Q d e x y j bound := by
    rw [k]
    exact and_congr_right (fun h => raw_admits_iff h)
  obtain ⟨m,h,least⟩ := M.laws.foundation X (nonempty_set ((read _).mpr ⟨hn,A⟩))
  obtain ⟨hw,p⟩ := (read _).mp h
  exact ⟨m,hw,p,fun j hj hit => least _ hj ((read _).mpr ⟨budget_omega_down hw hj,hit⟩)⟩

theorem tape_admits_of_cut {f g J : M.obj}
    (IL : LiteralInclusion L U f) (IR : LiteralInclusion R U g)
    (P : PairGraph U Q L.carrier R.carrier f g d e M.empty J)
    (D : MetricCuts U J) (hx : M.mem x U.carrier) (hy : M.mem y U.carrier)
    (k : bound.small J x y) :
    (x = U.id ∧ y = U.id) ∨ ∃ m, M.mem m M.omega ∧ Admits L R U Q d e x y m bound := by
  obtain ⟨r0,rle,rlt,rhit⟩ := D.rounded _ _ hx hy bound k
  obtain ⟨_,n,l,r,c,u,_,hw,W,V,C,lx,ry,rows,t,tm⟩ := (P.read _ _ hx hy r0).mp rhit
  obtain ⟨p,A,px⟩ := (raw_word_value U hw W).mp lx
  obtain ⟨q,B,qy⟩ := (raw_word_value U hw V).mp ry
  have a := map_at A.map px
  have b := map_at B.map qy
  by_cases z : n = M.empty
  · subst n
    exact .inl ⟨a.symm.trans A.start,b.symm.trans B.start⟩
  have tape := (tape_code_iff hw C t.1).mp t
  obtain ⟨s,h,le⟩ := positive_terminal_radius (bound := r0) z tape tm
  refine .inr ⟨n,hw,l,r,c,p,q,u,⟨W,V,C,?_,A,B,a,b,tape⟩,s,h,
    exact_radius_compare_trans le rle,fun bad => rlt (exact_radius_compare_trans bad le)⟩
  intro i hi
  obtain ⟨r,eq⟩ := positive_code_radius (tape.next i hi).1
  have j := rows _ _ _ _ hi (W.2 _ hi).2 (V.2 _ hi).2 (C.2 _ hi).2
  rw [eq] at j
  rcases unmix_row IL.embed IR.embed (q := r) j with ⟨a,b,ha,hb,ax,by',hit⟩|⟨a,b,ha,hb,ax,by',hit⟩
  · rw [IL.read _ ha] at ax
    rw [IL.read _ hb] at by'
    subst a b
    exact .inl ⟨_,eq,ha,hb,hit⟩
  rw [IR.read _ ha] at ax
  rw [IR.read _ hb] at by'
  subst a b
  exact .inr ⟨_,eq,ha,hb,hit⟩
end IU16410.DouchaMixed
