import SINPivotLevel16410

/-! Split an original internal weighted word at its original pivot.
Both surviving word products and precisely their respective original
allocations are constructed; the original product equals prefix times
pivot times suffix, in that order. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9200000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

def EdgeLevels (M : ZFCModel.{0}) (basis word levels n : M.obj) : Prop :=
  ∀ i x j U, M.mem i n → M.atPair word i x → M.atPair levels i j → M.atPair basis j U → M.mem x U

theorem dEdgeLevels (M : ZFCModel.{0}) (basis word levels n : Nat) :
    M.D (fun s => EdgeLevels M (s basis) (s word) (s levels) (s n)) := by
  unfold EdgeLevels
  sets16410

def LengthWord (M : ZFCModel.{0}) (O ω A mul e basis powers n x num den : M.obj) : Prop :=
  ∃ l lv alloc, M.Map l n A ∧ M.Map lv n ω ∧ RawWordValue M A mul e O l n x ∧
    EdgeLevels M basis l lv n ∧ WordAllocation M powers lv n num den alloc

theorem dLengthWord (M : ZFCModel.{0}) (O ω A mul e basis powers n x num den : Nat) :
    M.D (fun s => LengthWord M (s O) (s ω) (s A) (s mul) (s e) (s basis) (s powers)
      (s n) (s x) (s num) (s den)) := by
  unfold LengthWord
  repeat first | apply dRawWordValue | apply dWordAllocation | apply dEdgeLevels |
    apply D.graph | apply D.some | apply D.both

private theorem strict_offset {m f : M.obj} (F : NatOffset M m f) (hm : M.mem m M.omega)
    (mpos : m ≠ M.empty) :
    ∀ i, M.mem i M.omega → M.mem i (M.app f i) := by
  let P i := ∀ z, M.atPair f i z → M.mem i z
  have all : ∀ i, M.mem i M.omega → P i := by
    refine M.induct (M.env f) (fun s => ∀ z, M.atPair (s 1) (s 0) z → M.mem (s 0) z) (by sets16410) ?_ ?_
    · change P M.empty
      intro z h
      have eq : z = m := (map_at F.map h).symm.trans F.start
      subst z
      rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hm with e|p|p
      · exact (mpos e.symm).elim
      · exact p
      · exact (M.laws.empty_spec _ p).elim
    · intro i hi ih
      change P i at ih
      change P (M.succ i)
      intro z p
      have e := (map_at F.map p).symm.trans (F.step i hi)
      subst z
      have lt := ih _ (F.map.2 i hi).2
      apply (M.mem_succ _ _).mpr
      rcases M.omega_ord.2.2 _ _ (M.laws.infinity.1.2 _ hi) (F.map.2 _ hi).1 with e|h|h
      · exact .inr e
      · exact .inl h
      · rcases (M.mem_succ _ _).mp h with b|e
        · exact (not_self M _ (M.omega_ord.2.1 _ (F.map.2 _ hi).1 _ lt _ b)).elim
        · exact (not_self M _ (e ▸ lt)).elim
  exact fun i hi => all i hi _ (F.map.2 i hi).2

private theorem identity_subgraph {a b : M.obj} (sub : M.sub a b) :
    ∃ f, M.Map f a b ∧ M.InjOn f a ∧ ∀ i, M.mem i a → M.app f i = i := by
  obtain ⟨r,hr⟩ := M.relate a b (M.env a) (fun s => s 1 = s 0) (by sets16410)
  obtain ⟨rm,read⟩ := Rel.map hr (fun i hi => ⟨i,sub i hi,rfl,fun _ _ e => e⟩)
  exact ⟨r,rm,fun x y hx hy e => (read x hx).symm.trans (e.trans (read y hy)),read⟩

private theorem offset_subgraph {a b n f : M.obj} (F : NatOffset M n f)
    (ha : M.mem a M.omega) (eb : M.app f a = b) :
    ∃ g, M.Map g a b ∧ M.InjOn g a ∧ ∀ i, M.mem i a → M.app g i = M.app f i := by
  obtain ⟨r,hr⟩ := M.relate a b (M.env f) (fun s => M.atPair (s 2) (s 0) (s 1)) (by sets16410)
  have dom (i) (hi : M.mem i a) : M.mem i M.omega := M.omega_ord.1 _ ha _ hi
  obtain ⟨rm,rd⟩ := Rel.map hr (fun i hi =>
    ⟨_,eb ▸ (nat_offset_order F (dom i hi) ha).mp hi,(F.map.2 i (dom i hi)).2,fun _ _ e => (map_at F.map e).symm⟩)
  have eq (i) (hi : M.mem i a) : M.app r i = M.app f i := (map_at F.map (rd i hi)).symm
  exact ⟨r,rm,fun x y hx hy e => nat_offset_injective F x y (dom x hx) (dom y hy)
    ((eq x hx).symm.trans (e.trans (eq y hy))),eq⟩

theorem split_weighted_pivot (G : GroupCode M)
    {basis powers n l lv alloc x num den j L R : M.obj}
    (hn : M.mem n M.omega) (hj : M.mem j n)
    (lm : M.Map l n G.carrier) (vm : M.Map lv n M.omega) (w : WordValue G l n x)
    (edges : EdgeLevels M basis l lv n) (allocBlocks : WordAllocation M powers lv n num den alloc)
    (pre : PrefixNumerator M num alloc j L) (post : SuffixNumerator M num alloc n (M.succ j) R) :
    ∃ k a b, M.mem k n ∧ x = G.prod (G.prod a (M.app l j)) b ∧
      LengthWord M M.empty M.omega G.carrier G.mul G.id basis powers j a L den ∧
      LengthWord M M.empty M.omega G.carrier G.mul G.id basis powers k b R den := by
  have jω := M.omega_ord.1 _ hn _ hj
  have sjω := M.laws.infinity.1.2 _ jω
  have sjn : M.succ j = n ∨ M.mem (M.succ j) n := by
    rcases M.omega_ord.2.2 _ _ sjω hn with e|p|p
    · exact .inl e
    · exact .inr p
    · rcases (M.mem_succ _ _).mp p with b|e
      · exact (not_self M _ (M.omega_ord.2.1 _ hn _ hj _ b)).elim
      · exact (not_self M _ (e ▸ hj)).elim
  have jsub := M.omega_ord.2.1 _ hn _ hj
  obtain ⟨k,f,l0,r0,hk,F,eN,l0m,r0m,J⟩ := split_existing_map sjω hn sjn lm
  obtain ⟨l1,l1m,l1read⟩ := restrict_map lm jsub
  obtain ⟨lv1,lv1m,lv1read⟩ := restrict_map vm jsub
  obtain ⟨rv,rvm,rvread⟩ := shift_restrict_map F hk eN vm
  obtain ⟨id,im,ii,ird⟩ := identity_subgraph jsub
  obtain ⟨fr,frm,fri,frr⟩ := offset_subgraph F hk eN
  obtain ⟨L',LA,Lr,LAlloc⟩ := restrict_allocation vm lv1m im ii
    (fun i hi => (lv1read i hi).trans (congrArg (M.app lv) (ird i hi).symm)) allocBlocks
  obtain ⟨R',RA,Rr,RAlloc⟩ := restrict_allocation vm rvm frm fri
    (fun i hi => (rvread i hi).trans (congrArg (M.app lv) (frr i hi).symm)) allocBlocks
  have eql : L' = L := by
    apply M.laws.ext
    intro z
    apply (Lr z).trans
    refine Iff.trans ?_ (pre z).symm
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro ⟨i,p,hi,ip,pz⟩
      have ep := (map_at im ip).symm.trans (ird i hi)
      exact ⟨i,hi,ep ▸ pz⟩
    · rintro ⟨i,hi,iz⟩
      exact ⟨i,i,hi,Eq.mp (congrArg (M.atPair id i) (ird i hi)) (im.2 i hi).2,iz⟩
  have eqr : R' = R := by
    apply M.laws.ext
    intro z
    apply (Rr z).trans
    refine Iff.trans ?_ (post z).symm
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro ⟨i,p,hi,ip,pz⟩
      have e := (map_at frm ip).symm.trans (frr i hi)
      have iω := M.omega_ord.1 _ hk _ hi
      exact ⟨p,eN ▸ e.symm ▸ (nat_offset_order F iω hk).mp hi,
        e.symm ▸ nat_offset_disjoint F iω,pz⟩
    · rintro ⟨p,hp,pn,pz⟩
      obtain ⟨i,hi,ip⟩ := (nat_offset_range F hk p).mp ⟨eN.symm ▸ hp,pn⟩
      have e := (frr i hi).trans (map_at F.map ip)
      exact ⟨i,p,hi,e ▸ (frm.2 i hi).2,pz⟩
  subst L' R'
  have aRead : ∀ i, M.mem i j → M.app l1 i = M.app l0 i :=
    fun i hi => (l1read i hi).trans (J.left i ((M.mem_succ j i).mpr (.inl hi)))
  obtain ⟨a,aw,_⟩ := word_value_unique G jω l1m
  obtain ⟨b,bw,_⟩ := word_value_unique G hk r0m
  obtain ⟨p,pm⟩ := word_scan_exists G sjω l0m
  obtain ⟨lp,hm,atA⟩ := aw
  have jInTop : M.mem j (M.succ j) := (M.mem_succ j j).mpr (.inr rfl)
  have jInSuccTop : M.mem j (M.succ (M.succ j)) := (M.mem_succ _ _).mpr (.inl jInTop)
  have ae : M.app p j = a :=
    (scan_agree G sjω jω pm hm (fun i _ hi => (aRead i hi).symm) j jInSuccTop jInTop).trans
      (map_at hm.map atA)
  have pe : M.app p (M.succ j) = G.prod a (M.app l j) :=
    (pm.step _ jInTop).trans (by rw [ae,J.left _ jInTop])
  have l0w : WordValue G l0 (M.succ j) (G.prod a (M.app l j)) :=
    ⟨p,pm,pe ▸ (pm.map.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).2⟩
  have wholeWord : WordValue G l n (G.prod (G.prod a (M.app l j)) b) :=
    eN ▸ joined_word_value G sjω hk F J l0w bw
  obtain ⟨_,_,u⟩ := word_value_unique G hn lm
  have prod := (u x w).trans (u _ wholeWord).symm
  have ks : M.mem k n := eN ▸ strict_offset F sjω (M.succ_ne j) k hk
  refine ⟨k,a,b,ks,prod,?_ ,?_⟩
  · refine ⟨l1,lv1,LA,l1m,lv1m,(raw_word_value G jω l1m).mpr ⟨lp,hm,atA⟩,?_ ,LAlloc⟩
    intro i u m U hi iu im mU
    have ie := (l1read i hi).symm.trans (map_at l1m iu)
    have ve := (lv1read i hi).symm.trans (map_at lv1m im)
    exact edges i u m U (jsub i hi) (ie ▸ (lm.2 _ (jsub i hi)).2) (ve ▸ (vm.2 _ (jsub i hi)).2) mU
  · refine ⟨r0,rv,RA,r0m,rvm,(raw_word_value G hk r0m).mpr bw,?_ ,RAlloc⟩
    intro i u m U hi iu im mU
    have inN : M.mem (M.app f i) n := eN ▸ (nat_offset_order F (M.omega_ord.1 _ hk _ hi) hk).mp hi
    have ie := (J.right i hi).trans (map_at r0m iu)
    have ve := (rvread i hi).symm.trans (map_at rvm im)
    exact edges _ u m U inN (ie ▸ (lm.2 _ inN).2) (ve ▸ (vm.2 _ inN).2) mU

end IU16410.SINMetric

#print axioms IU16410.SINMetric.dLengthWord
#print axioms IU16410.SINMetric.split_weighted_pivot
