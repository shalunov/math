import SINFiniteOffset16410

/-! Concatenate actual ordered finite words and their original prefix
scans on the model's own concatenated ordinal. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

structure JoinedMap (M : ZFCModel.{0}) (A n k f l r p : M.obj) : Prop where
  map : M.Map p (M.app f k) A
  left : ∀ i, M.mem i n → M.app p i = M.app l i
  right : ∀ j, M.mem j k → M.app p (M.app f j) = M.app r j

theorem join_maps {A n k f l r : M.obj} (F : NatOffset M n f)
    (hk : M.mem k M.omega) (L : M.Map l n A) (R : M.Map r k A) :
    ∃ p, JoinedMap M A n k f l r p := by
  let pred (x y : M.obj) := M.mem x n ∧ M.atPair l x y ∨
    ∃ j, M.mem j k ∧ M.atPair f j x ∧ M.atPair r j y
  obtain ⟨p,hp⟩ := M.relate (M.app f k) A (push n (push l (push k (push f (M.env r)))))
    (fun s => (M.mem (s 0) (s 2) ∧ M.atPair (s 3) (s 0) (s 1)) ∨
      ∃ j, M.mem j (s 4) ∧ M.atPair (s 5) j (s 0) ∧ M.atPair (s 6) j (s 1)) (by sets16410)
  change M.Rel (M.app f k) A p pred at hp
  have rightDom (j) (hj : M.mem j k) : M.mem (M.app f j) (M.app f k) :=
    (nat_offset_order F (M.omega_ord.1 _ hk _ hj) hk).mp hj
  have leftDom (j) (hj : M.mem j n) : M.mem j (M.app f k) :=
    (nat_offset_partition F hk j).mpr (.inl hj)
  have clash {j x : M.obj} (a : M.atPair f j x) (h : M.mem x n) : False :=
    nat_offset_disjoint F (pair_domain F.map a).1 ((map_at F.map a).symm ▸ h)
  have inj {i j x : M.obj} (a : M.atPair f i x) (b : M.atPair f j x) : i = j :=
    nat_offset_injective F i j (pair_domain F.map a).1 (pair_domain F.map b).1
      ((map_at F.map a).trans (map_at F.map b).symm)
  obtain ⟨pm,read⟩ := Rel.map hp (fun i hi => by
    rcases (nat_offset_partition F hk i).mp hi with a|⟨j,hj,fj⟩
    · refine ⟨_,(L.2 i a).1,.inl ⟨a,(L.2 i a).2⟩,?_⟩
      rintro z _ (⟨_,p⟩|⟨j,_,b,_⟩)
      · exact (map_at L p).symm
      · exact (clash b a).elim
    · refine ⟨_,(R.2 j hj).1,.inr ⟨j,hj,fj,(R.2 j hj).2⟩,?_⟩
      rintro z _ (⟨b,_⟩|⟨s,_,b,c⟩)
      · exact (clash fj b).elim
      · have e := inj b fj
        subst s
        exact (map_at R c).symm)
  refine ⟨p,pm,fun i hi => ?_,fun j hj => ?_⟩
  · exact (map_at pm ((hp.2 _ _ (leftDom i hi) (L.2 i hi).1).mpr
      (.inl ⟨hi,(L.2 i hi).2⟩)))
  · exact (map_at pm ((hp.2 _ _ (rightDom j hj) (R.2 j hj).1).mpr
      (.inr ⟨j,hj,(F.map.2 _ (M.omega_ord.1 _ hk _ hj)).2,(R.2 j hj).2⟩)))

private def RawProd (M : ZFCModel.{0}) (mul x y z : M.obj) : Prop :=
  ∃ a, a = M.ordered x y ∧ M.atPair mul a z

private theorem dRawProd (M : ZFCModel.{0}) (mul x y z : Nat) :
    M.D (fun s => RawProd M (s mul) (s x) (s y) (s z)) := by unfold RawProd; sets16410

private theorem raw_prod (G : GroupCode M) {x y z : M.obj}
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    RawProd M G.mul x y z ↔ G.prod x y = z := by
  obtain ⟨P,hP,f⟩ := G.binary
  constructor
  · rintro ⟨_,rfl,h⟩
    exact map_at f h
  · rintro rfl
    exact ⟨_,rfl,(f.2 _ ((hP _).mpr ⟨x,y,hx,hy,rfl⟩)).2⟩

private theorem prev_of_succ_prefix {i n : M.obj} (hn : M.mem n M.omega)
    (h : M.mem (M.succ i) (M.succ n)) : M.mem i n := by
  rcases (M.mem_succ _ _).mp h with t|rfl
  · exact M.omega_ord.2.1 _ hn _ t _ ((M.mem_succ i i).mpr (.inr rfl))
  · exact (M.mem_succ _ _).mpr (.inr rfl)

/-- The actual concatenated word has exactly the product of the two
original finite products, on the same offset used by the roster join. -/
theorem joined_word_value (G : GroupCode M) {n k f l r p a b : M.obj}
    (hn : M.mem n M.omega) (hk : M.mem k M.omega) (F : NatOffset M n f)
    (J : JoinedMap M G.carrier n k f l r p)
    (L : WordValue G l n a) (R : WordValue G r k b) :
    WordValue G p (M.app f k) (G.prod a b) := by
  obtain ⟨u,U,uv⟩ := L
  obtain ⟨v,V,vv⟩ := R
  have mNat := (F.map.2 _ hk).1
  obtain ⟨w,W⟩ := word_scan_exists G mNat J.map
  have ntop := (M.mem_succ n n).mpr (.inr rfl)
  have nW : M.mem n (M.succ (M.app f k)) := by
    rw [← F.start,← F.step _ hk]
    have hzero : M.mem M.empty (M.succ k) := by
      rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hk with e|h|h
      · exact (M.mem_succ _ _).mpr (.inr e)
      · exact (M.mem_succ _ _).mpr (.inl h)
      · exact (M.laws.empty_spec _ h).elim
    exact (nat_offset_order F M.laws.infinity.1.1 (M.laws.infinity.1.2 _ hk)).mp hzero
  have wu : M.app w n = a :=
    (scan_agree G mNat hn W U (fun i _ hi => J.left i hi) n nW ntop).trans (map_at U.map uv)
  have aC := (pair_domain U.map uv).2
  let step (i : M.obj) := ∀ j x y, M.atPair f i j → M.atPair v i x → M.atPair w j y →
    RawProd M G.mul a x y
  have equations : ∀ i, M.mem i M.omega → step i := by
    refine M.induct (push f (push v (push w (push G.mul (M.env a)))))
      (fun s => ∀ j x y, M.atPair (s 1) (s 0) j → M.atPair (s 2) (s 0) x →
        M.atPair (s 3) j y → RawProd M (s 4) (s 5) x y)
      (by repeat first | apply dRawProd | apply D.every | apply D.imp | apply D.atPair) ?_ ?_
    · change step M.empty
      intro j x y fj vx wy
      have en := (map_at F.map fj).symm.trans F.start
      have eX := (map_at V.map vx).symm.trans V.start
      subst j x
      have eY := (map_at W.map wy).symm.trans wu
      subst y
      exact (raw_prod G aC G.unit_mem).mpr (G.unit_law _ aC).2
    · intro i hi ih
      change step i at ih
      change step (M.succ i)
      intro j x y fj vx wy
      have ij := (map_at F.map fj).symm.trans (F.step i hi)
      subst j
      have ik := prev_of_succ_prefix hk (pair_domain V.map vx).1
      have ijk : M.mem (M.app f i) (M.app f k) := (nat_offset_order F hi hk).mp ik
      have caseLeft := (M.mem_succ _ _).mpr (.inl ik)
      have caseRight := (M.mem_succ _ _).mpr (.inl ijk)
      have xeq := map_at V.map vx
      have yeq := map_at W.map wy
      subst x y
      have cV := (V.map.2 _ caseLeft).1
      have cW := (W.map.2 _ caseRight).1
      have inner := (raw_prod G aC cV).mp (ih _ _ _ (F.map.2 i hi).2
        (V.map.2 i caseLeft).2 (W.map.2 _ caseRight).2)
      have rC : M.mem (M.app r i) G.carrier := (J.right i ik) ▸ (J.map.2 _ ijk).1
      have eq : G.prod a (M.app v (M.succ i)) = M.app w (M.succ (M.app f i)) := by
        have assoc : G.prod (G.prod a (M.app v i)) (M.app r i) =
            G.prod a (G.prod (M.app v i) (M.app r i)) := G.assoc _ _ _ aC cV rC
        rw [V.step i ik,W.step _ ijk,J.right i ik,← inner,assoc]
      exact (raw_prod G aC (V.map.2 _ (pair_domain V.map vx).1).1).mpr eq
  have edge := (F.map.2 _ hk).2
  have wt := (W.map.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).2
  have raw := equations k hk _ _ _ edge vv wt
  have endEq := (raw_prod G aC (pair_domain V.map vv).2).mp raw
  exact ⟨w,W,endEq.symm ▸ wt⟩

end IU16410.SINMetric

#print axioms IU16410.SINMetric.join_maps
#print axioms IU16410.SINMetric.joined_word_value
