import DouchaSignedSquare16410
import FreeWordMaxBoundary16410

/-! A marked boundary calculation for two words on a single literal
signed alphabet. No outside-to-base interval lemma is assumed or proved. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option maxRecDepth 8000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric FreeWord
variable {M : ZFCModel.{0}}

/-- The specified letter is exterior to the base and belongs to the
specified factor; every later letter of the word is in the base. -/
structure ExteriorMark (M : ZFCModel.{0}) (B S n l i a : M.obj) : Prop where
  index : M.mem i n
  read : M.atPair l i a
  factor : M.mem a S
  exterior : ¬M.mem a B
  tail : ∀ j b, M.mem j n → M.mem i j → M.atPair l j b → M.mem b B

theorem dExteriorMark (M : ZFCModel.{0}) (B S n l i a : Nat) :
    M.D (fun s => ExteriorMark M (s B) (s S) (s n) (s l) (s i) (s a)) := by
  have h : M.D (fun s => M.mem (s i) (s n) ∧ M.atPair (s l) (s i) (s a) ∧
      M.mem (s a) (s S) ∧ ¬M.mem (s a) (s B) ∧
      ∀ j b, M.mem j (s n) → M.mem (s i) j → M.atPair (s l) j b → M.mem b (s B)) := by
    sets16410
  exact h.congr (fun _ => ⟨fun a => ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩,
    fun a => ⟨a.index,a.read,a.factor,a.exterior,a.tail⟩⟩)

private theorem signed_common {A C D B S T bo so to x : M.obj}
    (base : Signed M A B bo) (left : Signed M C S so) (right : Signed M D T to)
    (exactBase : ∀ u, M.mem u C → M.mem u D → M.mem u A)
    (L : M.mem x S) (R : M.mem x T) : M.mem x B := by
  obtain ⟨u,z,hu,hz,e⟩ := (left.letters x).mp L
  obtain ⟨v,t,hv,_,f⟩ := (right.letters x).mp R
  obtain ⟨eu,_⟩ := ordered_inj (e.symm.trans f)
  subst v
  exact (base.letters _).mpr ⟨u,z,exactBase u hu hv,hz,e⟩

private theorem opposite_in_source {A D B T p q x y : M.obj}
    (S : Signed M A B p) (U : Signed M D T q) (sub : M.sub A D)
    (hx : M.mem x B) (edge : M.atPair q x y) : M.mem y B := by
  have eq := (S.same_flip U sub hx).trans (map_at U.map edge)
  exact eq ▸ (S.map.2 _ hx).1

private def MarkInState (M : ZFCModel.{0}) (trace t i a : M.obj) : Prop :=
  ∃ w n l, M.atPair trace t w ∧ w = M.ordered n l ∧ M.mem i n ∧ M.atPair l i a

private theorem dMarkInState (M : ZFCModel.{0}) (trace t i a : Nat) :
    M.D (fun s => MarkInState M (s trace) (s t) (s i) (s a)) := by
  unfold MarkInState
  sets16410

private theorem index_succ_bound {t i : M.obj} (hi : M.mem i M.omega) (ht : M.mem t i) :
    M.mem (M.succ t) (M.succ i) := by
  have htN := M.omega_ord.1 _ hi _ ht
  have tsN := M.laws.infinity.1.2 t htN
  rcases M.omega_ord.2.2 _ _ tsN hi with e|l|r
  · exact (M.mem_succ _ _).mpr (.inr e)
  · exact (M.mem_succ _ _).mpr (.inl l)
  · rcases (M.mem_succ _ _).mp r with e|e
    · exact (not_self M t (M.omega_ord.2.1 _ htN _ e _ ht)).elim
    · exact (not_self M _ (e ▸ ht)).elim

private theorem index_prev_bound {t i : M.obj} (hi : M.mem i M.omega)
    (ht : M.mem (M.succ t) (M.succ i)) : M.mem t i := by
  have tt := (M.mem_succ t t).mpr (.inr rfl)
  rcases (M.mem_succ _ _).mp ht with e|e
  · exact M.omega_ord.2.1 _ hi _ e _ tt
  · exact e ▸ tt

private theorem zero_in_succ {n : M.obj} (hn : M.mem n M.omega) :
    M.mem M.empty (M.succ n) := by
  rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hn with e|h|h
  · exact (M.mem_succ _ _).mpr (.inr e)
  · exact (M.mem_succ _ _).mpr (.inl h)
  · exact (M.laws.empty_spec _ h).elim

/-- Up to the first push: the original left mark is never popped, and
every incoming letter consumed by a pop belongs to the base. -/
private theorem marked_pop_segment {A C D E n k l r i a trace stop m leftPart : M.obj}
    (Base : SignedGroupChart M A) (Left : SignedGroupChart M C) (Right : SignedGroupChart M D)
    (U : SignedGroupChart M E) (ab : M.sub A E) (cb : M.sub C E) (db : M.sub D E)
    (exactBase : ∀ x, M.mem x C → M.mem x D → M.mem x A)
    (hk : M.mem k M.omega) (L : M.Map l n U.letters)
    (R : M.Map r k U.letters) (RR : M.Map r k Right.letters)
    (left : ExteriorMark M Base.letters Left.letters n l i a)
    (P : FiniteRun M U.group.carrier U.opposite r k (M.ordered n l) trace)
    (hs : M.mem stop (M.succ k)) (noPush : ∀ t, M.mem t stop → ¬PushAt M U.opposite r trace t)
    (readLast : M.app trace stop = M.ordered m leftPart) :
    M.mem i m ∧ M.atPair leftPart i a ∧
      ∀ t, M.mem t stop → M.mem (M.app r t) Base.letters := by
  have sω := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hk) _ hs
  have prev := popped_left_prefix U.word_iff R hk P hs noPush
  have advance (t) (ht : M.mem t stop) (mark : MarkInState M trace t i a) :
      MarkInState M trace (M.succ t) i a ∧ M.mem (M.app r t) Base.letters := by
    have tk : M.mem t k := by
      rcases (M.mem_succ _ _).mp hs with h|e
      · exact M.omega_ord.2.1 _ hk _ h _ ht
      · exact e ▸ ht
    have live := index_succ_bound sω ht
    obtain ⟨n₀,f,_,F,_,pre,eq⟩ := prev t ((M.mem_succ _ _).mpr (.inl ht))
    obtain ⟨n₁,g,_,G,_,_,eq'⟩ := prev (M.succ t) live
    obtain ⟨w,n',f',tr,em,ix,read⟩ := mark
    obtain ⟨en,ef⟩ := ordered_inj (eq.symm.trans ((map_at P.map tr).trans em))
    subst n' f'
    have step := P.step t tk
    rw [eq,eq'] at step
    rcases step_read.mp step with ⟨ee,sub,b,last,cancel⟩|⟨_,_,_,wouldPush⟩
    · have caseI : M.mem i (M.succ n₁) := ee ▸ ix
      have before : M.mem i n₁ := by
        rcases (M.mem_succ _ _).mp caseI with h|h
        · exact h
        · have lastIsMark : b = a :=
            (map_at F (h ▸ last)).symm.trans (map_at F read)
          have ac : M.atPair U.opposite a (M.app r t) := lastIsMark ▸ cancel
          have aU := Left.signed.subletters U.signed cb _ left.factor
          have inverseRead : M.app U.opposite (M.app r t) = a :=
            (congrArg (M.app U.opposite) (map_at U.signed.map ac)).symm.trans
              (U.signed.involutive a aU)
          have rev : M.atPair U.opposite (M.app r t) a :=
            inverseRead ▸ (U.signed.map.2 _ (R.2 t tk).1).2
          have aRight := opposite_in_source Right.signed U.signed db (RR.2 t tk).1 rev
          exact (left.exterior (signed_common Base.signed Left.signed Right.signed
            exactBase left.factor aRight)).elim
      have ileft := sub _ _ (G.2 i before).2
      have unchanged : M.app g i = a := (map_at F ileft).symm.trans (map_at F read)
      have original := pre _ _ last
      have base := left.tail n₁ b (pair_domain L original).1 before original
      have nextRead : M.atPair trace (M.succ t) (M.ordered n₁ g) :=
        eq' ▸ (P.map.2 _ ((M.mem_succ _ _).mpr (by
          rcases (M.mem_succ _ _).mp hs with ss|e
          · have h : M.mem (M.succ t) (M.succ stop) := live
            rcases (M.mem_succ _ _).mp h with hh|hh
            · exact .inl (M.omega_ord.2.1 _ hk _ ss _ hh)
            · exact .inl (hh.symm ▸ ss)
          · exact (M.mem_succ _ _).mp (e ▸ live)))).2
      exact ⟨⟨_,n₁,g,nextRead,rfl,before,unchanged ▸ (G.2 i before).2⟩,
        opposite_in_source Base.signed U.signed ab base cancel⟩
    · exact (noPush _ ht ((push_at_iff R P tk eq).mpr wouldPush)).elim
  have all : ∀ t, M.mem t M.omega → M.mem t (M.succ stop) → MarkInState M trace t i a := by
    refine M.induct (push trace (push i (push a (M.env (M.succ stop)))))
      (fun s => M.mem (s 0) (s 4) → MarkInState M (s 1) (s 0) (s 2) (s 3))
      ((ZFCModel.D.atom M 0 4).imp (dMarkInState M 1 0 2 3)) ?_ ?_
    · intro _
      exact ⟨_,n,l,P.start_eq ▸ (P.map.2 _ (zero_in_succ hk)).2,rfl,left.index,left.read⟩
    · intro t _ ih live
      have h := index_prev_bound sω live
      exact (advance t h (ih ((M.mem_succ _ _).mpr (.inl h)))).1
  have atEnd := all stop sω ((M.mem_succ _ _).mpr (.inr rfl))
  obtain ⟨w,c,p,wr,ew,mi,hit⟩ := atEnd
  obtain ⟨e,f⟩ := ordered_inj (((map_at P.map wr).trans ew).symm.trans readLast)
  subst c p
  exact ⟨mi,hit,fun t ht => (advance t ht
    (all t (M.omega_ord.1 _ sω _ ht) ((M.mem_succ _ _).mpr (.inl ht)))).2⟩

/-- Multiply an already normalized left product with a marked word
from the other factor. The old mark survives at its original position,
and the right mark remains the last exterior mark in the output. -/
theorem marked_two_word_product {A C D E n k l r i a j b : M.obj}
    (Base : SignedGroupChart M A) (Left : SignedGroupChart M C) (Right : SignedGroupChart M D)
    (U : SignedGroupChart M E) (ab : M.sub A E) (cb : M.sub C E) (db : M.sub D E)
    (exactBase : ∀ x, M.mem x C → M.mem x D → M.mem x A)
    (hn : M.mem n M.omega) (hk : M.mem k M.omega)
    (L : M.Map l n U.letters) (RR : M.Map r k Right.letters)
    (redL : Reduced M U.opposite l) (redR : Reduced M U.opposite r)
    (left : ExteriorMark M Base.letters Left.letters n l i a)
    (right : ExteriorMark M Base.letters Right.letters k r j b) :
    ∃ outLen out mark, M.mem outLen M.omega ∧ M.Map out outLen U.letters ∧
      Reduced M U.opposite out ∧
      U.group.prod (M.ordered n l) (M.ordered k r) = M.ordered outLen out ∧
      M.mem i mark ∧ M.atPair out i a ∧
      ExteriorMark M Base.letters Right.letters outLen out mark b := by
  have R : M.Map r k U.letters :=
    ⟨RR.1,fun t ht => ⟨Right.signed.subletters U.signed db _ (RR.2 t ht).1,(RR.2 t ht).2⟩⟩
  obtain ⟨trace,stop,m,leftPart,s,f,first,suffix,g,out,T,hs,pops,_,mω,LP,_,_,last,
    sω,F,endpoint,_,_,split,_,G,join,red,prod⟩ :=
      maximal_boundary_product U.word_iff U.product hn hk L R redL redR
  obtain ⟨oldI,oldA,consumed⟩ :=
    marked_pop_segment Base Left Right U ab cb db exactBase hk L R RR left T hs pops last
  have notEarly : ¬M.mem j stop := fun h =>
    right.exterior ((map_at RR right.read) ▸ consumed j h)
  obtain ⟨t,ts,shifted⟩ := (nat_offset_range F sω j).mp ⟨endpoint.symm ▸ right.index,notEarly⟩
  have tω := M.omega_ord.1 _ sω _ ts
  have ft := map_at F.map shifted
  have onRight : M.app out (M.app g t) = b := by
    rw [join.right t ts,← split.right t ts,ft,map_at RR right.read]
  have nextMark := (nat_offset_order G tω sω).mp ts
  have origBefore : M.mem i (M.app g t) :=
    (nat_offset_partition G tω i).mpr (.inl oldI)
  have origInOutput : M.mem i (M.app g s) :=
    (nat_offset_partition G sω i).mpr (.inl oldI)
  have oldInOutput : M.atPair out i a :=
    ((join.left i oldI).trans (map_at LP oldA)) ▸ (join.map.2 i origInOutput).2
  refine ⟨M.app g s,out,M.app g t,(G.map.2 s sω).1,join.map,red,prod,origBefore,oldInOutput,
    ⟨nextMark,onRight ▸ (join.map.2 _ nextMark).2,right.factor,right.exterior,?_⟩⟩
  intro v c hv after read
  rcases (nat_offset_partition G sω v).mp hv with vL|⟨w,ws,edgew⟩
  · exact (nat_offset_disjoint G tω (M.omega_ord.2.1 _ mω _ vL _ after)).elim
  · have gw := map_at G.map edgew
    have wω := M.omega_ord.1 _ sω _ ws
    have lo := (nat_offset_order G tω wω).mpr (gw.symm ▸ after)
    have fwAfter := (nat_offset_order F tω wω).mp lo
    have fwIn := (nat_offset_order F wω sω).mp ws
    have same : M.app r (M.app f w) = c := by
      calc
        _ = M.app suffix w := split.right w ws
        _ = M.app out (M.app g w) := (join.right w ws).symm
        _ = M.app out v := congrArg (M.app out) gw
        _ = c := map_at join.map read
    exact right.tail _ c (endpoint ▸ fwIn) (ft ▸ fwAfter)
      (same ▸ (RR.2 _ (endpoint ▸ fwIn)).2)

end IU16410.DouchaMixed
