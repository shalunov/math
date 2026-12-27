import Price16410
import DouchaRunAugmentedPivot16410

/-! Append a charged row to actual paired columns. Both product
scans and the budget are extended as internal functions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {U : GroupCode M}
variable {Q n l r p t e L R f g d h B F x y a b : M.obj}

theorem extend_map_read {A u : M.obj} (P : M.Map p n A)
    (T : M.Map t (M.succ n) A) (pre : FreeWord.Prefix M p t)
    (top : M.atPair t n u) :
    (∀ i, M.mem i n → M.app t i = M.app p i) ∧ M.app t n = u :=
  ⟨fun i hi => map_at T (pre _ _ (P.2 i hi).2),map_at T top⟩

theorem append_word_value (hn : M.mem n M.omega)
    (L0 : M.Map l n U.carrier) (L1 : M.Map r (M.succ n) U.carrier)
    (pre : FreeWord.Prefix M l r) (top : M.atPair r n a)
    (val : RawWordValue M U.carrier U.mul U.id M.empty l n x) :
    RawWordValue M U.carrier U.mul U.id M.empty r (M.succ n) (U.prod x a) := by
  obtain ⟨p,P,hit⟩ := (raw_word_value U hn L0).mp val
  have nw := M.laws.infinity.1.2 n hn
  obtain ⟨q,S⟩ := word_scan_exists U nw L1
  have endN : M.mem n (M.succ n) := (M.mem_succ _ _).mpr (.inr rfl)
  have endS : M.mem (M.succ n) (M.succ (M.succ n)) := (M.mem_succ _ _).mpr (.inr rfl)
  have endN' := (M.mem_succ _ _).mpr (.inl endN)
  have prev := scan_agree U nw hn S P (fun i _ hi => map_at L1 (pre _ _ (L0.2 i hi).2))
    n endN' endN
  have product : M.app q (M.succ n) = U.prod x a := by
    rw [S.step n endN,prev,map_at P.map hit,map_at L1 top]
  exact (raw_word_value U nw L1).mpr ⟨q,S,product ▸ (S.map.2 _ endS).2⟩

theorem append_budget (hn : M.mem n M.omega) (T : BudgetTape M e n Q t)
    (E : M.Map e n Q) (E' : M.Map r (M.succ n) Q)
    (pre : FreeWord.Prefix M e r) (top : M.atPair r n a)
    (hb : M.mem b Q) (v : BudgetStep M M.omega M.empty M.one (M.app t n) a b) :
    ∃ u, BudgetTape M r (M.succ n) Q u ∧ M.app u (M.succ n) = b := by
  obtain ⟨u,uMap,ext,last⟩ := FreeWord.append_map T.graph hb
  obtain ⟨old,new⟩ := extend_map_read T.graph uMap ext last
  refine ⟨u,⟨uMap,(old _ (budget_zero_in_prefix hn)).trans T.initial,?_⟩,new⟩
  intro i hi
  rcases (M.mem_succ _ _).mp hi with il|rfl
  · rw [old i hi,old _ (budget_succ_in_prefix hn il),map_at E' (pre _ _ (E.2 i il).2)]
    exact T.next _ il
  · rw [new,old _ hi,map_at E' top]
    exact v

structure PairGraph (U : GroupCode M) (Q L R f g d h B F : M.obj) : Prop where
  product : M.Product M.omega M.omega Q
  read : ∀ x y, M.mem x U.carrier → M.mem y U.carrier → ∀ q : Radius M,
    q.small F x y ↔ PairedBudget M M.omega M.empty M.one Q U.carrier U.mul U.id
      L R f g d h B x y q.num q.den

theorem PairGraph.upper (P : PairGraph U Q L R f g d h B F)
    (hx : M.mem x U.carrier) (hy : M.mem y U.carrier)
    {u v : Radius M} (le : u.le v) (z : u.small F x y) : v.small F x y := by
  obtain ⟨_,n,l,r,e,t,m,nw,lm,rm,em,lx,ry,rows,tape,last⟩ := (P.read _ _ hx hy u).mp z
  refine (P.read _ _ hx hy v).mpr ⟨radius_valid v,n,l,r,e,t,m,nw,lm,rm,em,lx,ry,rows,tape,?_⟩
  rcases last with empty|⟨ne,a,b,c,eq,atN,hr,cmp⟩
  · exact .inl empty
  · let w := actual_radius hr
    exact .inr ⟨ne,a,b,c,eq,atN,hr,(compare_iff w v).mpr
      (exact_radius_compare_trans ((compare_iff w u).mp cmp) le)⟩

theorem charged_step {q r : Radius M}
    (hn : M.mem n M.omega) (T : BudgetTape M e n Q t)
    (H : Terminal M M.omega M.empty M.one n t q.num q.den)
    (u : Radius M) (sum : q.sum u r) :
    ∃ s : Radius M, s.le r ∧ BudgetStep M M.omega M.empty M.one
      (M.app t n) (M.ordered u.num u.den) (M.ordered s.num s.den) := by
  by_cases z : n = M.empty
  · subst n
    obtain ⟨a,ha⟩ := radius_sum_exists u q
    obtain ⟨_,_,_,_,w,p,fq,fu,_,mq,mu,_⟩ := price_three q u q
    obtain ⟨_,_,i⟩ := finite_tagged_sum fq fu
    obtain ⟨_,_,j⟩ := finite_tagged_sum fu fq
    have le := token_mass_monotone w p (price_add fu fq mu mq j ha)
      (price_add fq fu mq mu i sum) (small_of_equinum (tagged_swap_card j i))
    exact ⟨u,exact_radius_compare_trans (radius_sum_strict_left ha).1 le,
      positive_code u,positive_code u,.inl ⟨T.initial,rfl⟩⟩
  obtain ⟨a,eq,le⟩ := positive_terminal_radius z T H
  obtain ⟨s,hs⟩ := radius_sum_exists a u
  exact ⟨s,price_mono_left le hs sum,positive_code u,positive_code s,
    .inr ⟨_,_,_,_,_,_,eq,rfl,rfl,radius_valid a,(add_iff a u s).mpr hs⟩⟩

theorem PairGraph.append (P : PairGraph U Q L R f g d h B F)
    (hx : M.mem x U.carrier) (hy : M.mem y U.carrier)
    (ha : M.mem a U.carrier) (hb : M.mem b U.carrier)
    {q u v : Radius M} (sum : q.sum u v) (z : q.small F x y)
    (edge : PairedRow M M.omega M.empty L R f g d h B a b (M.ordered u.num u.den)) :
    v.small F (U.prod x a) (U.prod y b) := by
  obtain ⟨_,n,l,r,e,t,m,nw,lm,rm,em,lx,ry,rows,tape,last⟩ := (P.read _ _ hx hy q).mp z
  have T := (tape_code_iff nw em tape.1).mp tape
  obtain ⟨s,le,step⟩ := charged_step nw T last u sum
  obtain ⟨l',L1,lp,la⟩ := FreeWord.append_map lm ha
  obtain ⟨r',R1,rp,rb⟩ := FreeWord.append_map rm hb
  obtain ⟨e',E1,ep,eu⟩ := FreeWord.append_map em
    ((P.product _).mpr ⟨_,_,u.numNat,u.denNat,rfl⟩)
  obtain ⟨t',T1,ts⟩ := append_budget nw T em E1 ep eu
    ((P.product _).mpr ⟨_,_,s.numNat,s.denNat,rfl⟩) step
  have nw' := M.laws.infinity.1.2 _ nw
  refine (P.read _ _ (product_mem U hx ha) (product_mem U hy hb) v).mpr
    ⟨radius_valid v,_,l',r',e',t',_,nw',L1,R1,E1,append_word_value nw lm L1 lp la lx,
      append_word_value nw rm R1 rp rb ry,?_,(tape_code_iff nw' E1 rfl).mpr T1,
      .inr ⟨M.succ_ne _,_,_,_,rfl,ts ▸ (T1.graph.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).2,
        radius_valid s,(compare_iff s v).mpr le⟩⟩
  intro i j k c hi ij ik ic
  rw [← map_at L1 ij,← map_at R1 ik,← map_at E1 ic]
  rcases (M.mem_succ _ _).mp hi with il|rfl
  · rw [map_at L1 (lp _ _ (lm.2 _ il).2),map_at R1 (rp _ _ (rm.2 _ il).2),
      map_at E1 (ep _ _ (em.2 _ il).2)]
    exact rows _ _ _ _ il (lm.2 _ il).2 (rm.2 _ il).2 (em.2 _ il).2
  · rw [map_at L1 la,map_at R1 rb,map_at E1 eu]
    exact edge
end IU16410.DouchaMixed
