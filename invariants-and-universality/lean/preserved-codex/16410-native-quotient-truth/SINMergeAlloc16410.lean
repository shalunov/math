import SINWeightedWord16410
import SINJoinWord16410
import SINCardinalProduct16410

/-! Exact common-denominator union of two genuine word allocations.
Only set-coded finite domains and their actual partitions are used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7400000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

def Tagged (M : ZFCModel.{0}) (L R T : M.obj) : Prop :=
  ∀ z, M.mem z T ↔ (∃ x, M.mem x L ∧ z = M.ordered M.empty x) ∨
    (∃ x, M.mem x R ∧ z = M.ordered M.one x)

private def MergeRead (M : ZFCModel.{0}) (o one shift a r i t : M.obj) : Prop :=
  (∃ u v j, j = M.ordered u v ∧ t = M.ordered o j ∧ M.atPair a i u) ∨
  ∃ u v j k, j = M.ordered u v ∧ t = M.ordered one j ∧ M.atPair shift k i ∧ M.atPair r k u

private theorem dMergeRead (M : ZFCModel.{0}) (o one shift a r i t : Nat) :
    M.D (fun s => MergeRead M (s o) (s one) (s shift) (s a) (s r) (s i) (s t)) := by
  unfold MergeRead
  sets16410

private theorem read_left {a r f i x y : M.obj} :
    MergeRead M M.empty M.one f a r i (M.ordered M.empty (M.ordered x y)) ↔ M.atPair a i x := by
  constructor
  · rintro (⟨u,v,_,rfl,e,p⟩|⟨u,v,_,k,rfl,e,j,p⟩)
    · obtain ⟨_,e⟩ := ordered_inj e
      obtain ⟨rfl,rfl⟩ := ordered_inj e
      exact p
    · exact (M.succ_ne _ (ordered_inj e).1.symm).elim
  · exact fun p => .inl ⟨x,y,_,rfl,rfl,p⟩

private theorem read_right {a r f i x y : M.obj} :
    MergeRead M M.empty M.one f a r i (M.ordered M.one (M.ordered x y)) ↔
      ∃ j, M.atPair f j i ∧ M.atPair r j x := by
  constructor
  · rintro (⟨u,v,_,rfl,e,p⟩|⟨u,v,_,k,rfl,e,j,p⟩)
    · exact (M.succ_ne _ (ordered_inj e).1).elim
    · obtain ⟨_,e⟩ := ordered_inj e
      obtain ⟨rfl,rfl⟩ := ordered_inj e
      exact ⟨k,j,p⟩
  · rintro ⟨j,p,q⟩
    exact .inr ⟨x,y,_,j,rfl,rfl,p,q⟩

private theorem tagged_image {P T N F tag S : M.obj} (fm : M.Map F T N)
    (inj : M.InjOn F T) (fit : ∀ p, M.mem p P → M.mem (M.ordered tag p) T)
    (image : ∀ z, M.mem z S ↔ ∃ p, M.mem p P ∧ M.atPair F (M.ordered tag p) z) :
    M.Equinum P S := by
  obtain ⟨R,hR⟩ := M.relate P S (push F (M.env tag))
    (fun s => ∃ z, z = M.ordered (s 3) (s 0) ∧ M.atPair (s 2) z (s 1)) (by sets16410)
  change M.Rel P S R (fun p z => ∃ u, u = M.ordered tag p ∧ M.atPair F u z) at hR
  obtain ⟨Q,hQ⟩ := M.relate S P (push F (M.env tag))
    (fun s => ∃ z, z = M.ordered (s 3) (s 1) ∧ M.atPair (s 2) z (s 0)) (by sets16410)
  change M.Rel S P Q (fun z p => ∃ u, u = M.ordered tag p ∧ M.atPair F u z) at hQ
  refine antisymm (disjoint_codes hR (fun p hp => ?_) ?_) (disjoint_codes hQ (fun z hz => ?_) ?_)
  · have edge := (fm.2 _ (fit p hp)).2
    exact ⟨_,(image _).mpr ⟨p,hp,edge⟩,_,rfl,edge⟩
  · rintro x y z hx hy _ ⟨_,rfl,p⟩ ⟨_,rfl,q⟩
    exact (ordered_inj (inj _ _ (fit x hx) (fit y hy) ((map_at fm p).trans (map_at fm q).symm))).2
  · obtain ⟨p,hp,pz⟩ := (image z).mp hz
    exact ⟨p,hp,_,rfl,pz⟩
  · rintro x y z _ _ _ ⟨_,rfl,p⟩ ⟨_,rfl,q⟩
    exact (map_at fm p).symm.trans (map_at fm q)

theorem merge_word_allocation {n k f Lvl Rvl lv powers a b c d aL aR L R T den N F : M.obj}
    (hk : M.mem k M.omega) (off : NatOffset M n f)
    (lvBoth : JoinedMap M M.omega n k f Lvl Rvl lv)
    (lm : M.Map Lvl n M.omega) (rm : M.Map Rvl k M.omega)
    (Lalloc : WordAllocation M powers Lvl n a b aL)
    (Ralloc : WordAllocation M powers Rvl k c d aR)
    (lProd : M.Product a d L) (rProd : M.Product c b R)
    (sum : Tagged M L R T) (common : M.Product b d den)
    (fm : M.Map F T N) (fi : M.InjOn F T) (fo : M.Onto F T N) :
    ∃ A, WordAllocation M powers lv (M.app f k) N den A := by
  let pred (i j : M.obj) := ∃ t, M.atPair F t j ∧ MergeRead M M.empty M.one f aL aR i t
  let env := push F (push M.empty (push M.one (push f (push aL (M.env aR)))))
  obtain ⟨A,read⟩ := M.relate (M.app f k) N env
    (fun s => ∃ t, M.atPair (s 2) t (s 1) ∧
      MergeRead M (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) t)
    (D.some ((D.atPair M 6 0 2).both (dMergeRead M 7 8 9 10 11 1 0)))
  change M.Rel (M.app f k) N A pred at read
  have domain {i j} (h : M.atPair A i j) : M.mem i (M.app f k) ∧ M.mem j N := by
    obtain ⟨x,y,hx,hy,e⟩ := read.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    exact ⟨hx,hy⟩
  have leftDom {i} (hi : M.mem i n) : M.mem i (M.app f k) :=
    (nat_offset_partition off hk i).mpr (.inl hi)
  have rightDom {i j} (hi : M.mem i k) (e : M.atPair f i j) : M.mem j (M.app f k) :=
    (nat_offset_partition off hk j).mpr (.inr ⟨i,hi,e⟩)
  have rightMiss {i j} (e : M.atPair f i j) : ¬M.mem j n :=
    (map_at off.map e) ▸ nat_offset_disjoint off (pair_domain off.map e).1
  have leftTag {p} (h : M.mem p L) : M.mem (M.ordered M.empty p) T := (sum _).mpr (.inl ⟨p,h,rfl⟩)
  have rightTag {p} (h : M.mem p R) : M.mem (M.ordered M.one p) T := (sum _).mpr (.inr ⟨p,h,rfl⟩)
  have gauge {j t u} (p : M.atPair F t j) (q : M.atPair F u j) : t = u :=
    fi _ _ (pair_domain fm p).1 (pair_domain fm q).1 ((map_at fm p).trans (map_at fm q).symm)
  have shift_inj {i j p} (a : M.atPair f i p) (b : M.atPair f j p) : i = j :=
    nat_offset_injective off i j (pair_domain off.map a).1 (pair_domain off.map b).1
      ((map_at off.map a).trans (map_at off.map b).symm)
  refine ⟨A,⟨fun _ _ h => domain h,?_ ,?_⟩⟩
  · intro j jN
    obtain ⟨t,tT,map⟩ := fo j jN
    have edge : M.atPair F t j := map ▸ (fm.2 t tT).2
    rcases (sum t).mp tT with ⟨s,sL,rfl⟩|⟨s,sR,rfl⟩
    · obtain ⟨x,y,xa,yd,rfl⟩ := (lProd s).mp sL
      obtain ⟨i,hi,old,unique⟩ := Lalloc.2.1 x xa
      refine ⟨i,leftDom hi,(read.2 _ _ (leftDom hi) jN).mpr
        ⟨_,edge,read_left.mpr old⟩,?_⟩
      intro p hp hit
      obtain ⟨u,e,rd⟩ := (read.2 _ _ hp jN).mp hit
      have eq := gauge e edge
      subst u
      have rl := read_left.mp rd
      exact unique p (Lalloc.1 _ _ rl).1 rl
    · obtain ⟨x,y,xc,yb,rfl⟩ := (rProd s).mp sR
      obtain ⟨i,hi,old,unique⟩ := Ralloc.2.1 x xc
      have iω := M.omega_ord.1 _ hk _ hi
      have fedge := (off.map.2 i iω).2
      have fdom := rightDom hi fedge
      refine ⟨_,fdom,(read.2 _ _ fdom jN).mpr ⟨_,edge,read_right.mpr ⟨i,fedge,old⟩⟩,?_⟩
      intro p hp hit
      obtain ⟨u,e,rd⟩ := (read.2 _ _ hp jN).mp hit
      have eq := gauge e edge
      subst u
      obtain ⟨k,fk,rr⟩ := read_right.mp rd
      have kk := unique k (Ralloc.1 _ _ rr).1 rr
      exact (map_at off.map fk).symm.trans (kk ▸ rfl)
  · intro i w v ii iw wv
    obtain ⟨S,ss⟩ := M.cut N (push A (M.env i))
      (fun s => M.atPair (s 1) (s 2) (s 0)) (by sets16410)
    have sec (j) : M.mem j S ↔ M.mem j N ∧ M.atPair A i j := ss j
    obtain ⟨P,hP⟩ := M.cartesian S v
    refine ⟨S,P,sec,hP,?_⟩
    rcases (nat_offset_partition off hk i).mp ii with hin|⟨j,jk,fj⟩
    · have wl : M.atPair Lvl i w := by
        have e := (lvBoth.left i hin).symm.trans (map_at lvBoth.map iw)
        exact e ▸ (lm.2 i hin).2
      obtain ⟨S₀,P₀,s₀,p₀,e₀⟩ := Lalloc.2.2 i w v hin wl wv
      obtain ⟨X,hX⟩ := M.cartesian S₀ d
      have fits (x) (hx : M.mem x X) : M.mem (M.ordered M.empty x) T := by
        obtain ⟨u,z,hu,hz,rfl⟩ := (hX x).mp hx
        exact leftTag ((lProd _).mpr ⟨u,z,((s₀ u).mp hu).1,hz,rfl⟩)
      have images (z) : M.mem z S ↔ ∃ x, M.mem x X ∧ M.atPair F (M.ordered M.empty x) z := by
        constructor
        · intro h
          obtain ⟨zN,az⟩ := (sec _).mp h
          obtain ⟨t,ft,rt⟩ := (read.2 _ _ ii zN).mp az
          rcases (sum t).mp (pair_domain fm ft).1 with ⟨s,sL,rfl⟩|⟨s,sR,rfl⟩
          · obtain ⟨u,y,ua,yd,rfl⟩ := (lProd s).mp sL
            exact ⟨_,(hX _).mpr ⟨u,y,(s₀ _).mpr ⟨ua,read_left.mp rt⟩,yd,rfl⟩,ft⟩
          · obtain ⟨u,y,_,_,rfl⟩ := (rProd s).mp sR
            obtain ⟨j,fj,_⟩ := read_right.mp rt
            exact (rightMiss fj hin).elim
        · rintro ⟨x,hx,fx⟩
          have zn := (pair_domain fm fx).2
          obtain ⟨u,y,us,_,rfl⟩ := (hX x).mp hx
          exact (sec _).mpr ⟨zn,(read.2 _ _ ii zn).mpr ⟨_,fx,read_left.mpr ((s₀ _).mp us).2⟩⟩
      obtain ⟨Q,hQ⟩ := M.cartesian X v
      have eq := tagged_image fm fi fits images
      exact equinum_transitive (product_equinum hP hQ (antisymm (sym_bound eq) (small_of_equinum eq))
        (antisymm (M.refl_bound v) (M.refl_bound v)))
        (rescale_left_piece p₀ hX hQ common e₀)
    · have jw : M.atPair Rvl j w := by
        have e := (lvBoth.right j jk).symm.trans ((congrArg (M.app lv) (map_at off.map fj)).trans
          (map_at lvBoth.map iw))
        exact e ▸ (rm.2 j jk).2
      obtain ⟨S₀,P₀,s₀,p₀,e₀⟩ := Ralloc.2.2 j w v jk jw wv
      obtain ⟨X,hX⟩ := M.cartesian S₀ b
      have fits (x) (hx : M.mem x X) : M.mem (M.ordered M.one x) T := by
        obtain ⟨u,z,hu,hz,rfl⟩ := (hX x).mp hx
        exact rightTag ((rProd _).mpr ⟨u,z,((s₀ u).mp hu).1,hz,rfl⟩)
      have images (z) : M.mem z S ↔ ∃ x, M.mem x X ∧ M.atPair F (M.ordered M.one x) z := by
        constructor
        · intro h
          obtain ⟨zN,az⟩ := (sec _).mp h
          obtain ⟨t,ft,rt⟩ := (read.2 _ _ ii zN).mp az
          rcases (sum t).mp (pair_domain fm ft).1 with ⟨s,sL,rfl⟩|⟨s,sR,rfl⟩
          · obtain ⟨u,y,_,_,rfl⟩ := (lProd s).mp sL
            exact (rightMiss fj (Lalloc.1 _ _ (read_left.mp rt)).1).elim
          · obtain ⟨u,y,uc,yb,rfl⟩ := (rProd s).mp sR
            obtain ⟨k,ed,old⟩ := read_right.mp rt
            have kj := shift_inj ed fj
            subst k
            exact ⟨_,(hX _).mpr ⟨u,y,(s₀ _).mpr ⟨uc,old⟩,yb,rfl⟩,ft⟩
        · rintro ⟨x,hx,fx⟩
          have zn := (pair_domain fm fx).2
          obtain ⟨u,y,us,_,rfl⟩ := (hX x).mp hx
          exact (sec _).mpr ⟨zn,(read.2 _ _ ii zn).mpr
            ⟨_,fx,read_right.mpr ⟨j,fj,((s₀ _).mp us).2⟩⟩⟩
      obtain ⟨Q,hQ⟩ := M.cartesian X v
      have eq := tagged_image fm fi fits images
      exact equinum_transitive (product_equinum hP hQ (antisymm (sym_bound eq) (small_of_equinum eq))
        (antisymm (M.refl_bound v) (M.refl_bound v)))
        (rescale_right_piece p₀ hX hQ common e₀)

end IU16410.SINMetric

#print axioms IU16410.SINMetric.merge_word_allocation
