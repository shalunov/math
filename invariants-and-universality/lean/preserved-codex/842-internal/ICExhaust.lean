import ICInner
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l m f g p q u v t s r A C D H K : V}

namespace ZF
variable (h : ZF z w)
include h

theorem compactJoin (ka : compact w C a) (kb : compact w C b)
    (un : ∀ t, e t c ↔ e t a ∨ e t b) : compact w C c := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨ac,u,ou,cu⟩ := ka
  obtain ⟨bc,v,ov,cv⟩ := kb
  obtain ⟨s,hs⟩ := h.sep C (fun t => ¬e t c) (by fm)
  refine ⟨fun t tc => ((un _).mp tc).elim (ac t) (bc t),s,
    ⟨fun _ t => ((hs _).mp t).1,?_⟩,hs⟩
  intro x xs
  obtain ⟨xc,nc⟩ := (hs _).mp xs
  obtain ⟨i,ni,pi⟩ := ou.2 x ((cu _).mpr ⟨xc,fun xa => nc ((un _).mpr (.inl xa))⟩)
  obtain ⟨j,nj,pj⟩ := ov.2 x ((cv _).mpr ⟨xc,fun xb => nc ((un _).mpr (.inr xb))⟩)
  have high : ∃ k, N w k ∧ sub i k ∧ sub j k := by
    rcases h.tri ni nj with ij|rfl|ji
    · exact ⟨j,nj,h.transNat nj _ ij,.refl _⟩
    · exact ⟨i,ni,.refl _,.refl _⟩
    · exact ⟨i,ni,.refl _,h.transNat ni _ ji⟩
  obtain ⟨k,nk,ik,jk⟩ := high
  refine ⟨k,nk,?_⟩
  intro y yc a'
  have ag : agrees k x y := a'
  exact (hs _).mpr ⟨yc,fun yk => ((un _).mp yk).elim
    ((cu _).mp (pi y yc (ag.restrict ik))).2 ((cv _).mp (pj y yc (ag.restrict jk))).2⟩

theorem compactPartial (ff : fn f (N w) (compact w C)) (ni : N w i)
    (p : prefixUnion f i a) : compact w C a := by
  have : Nonempty V := ⟨z⟩
  refine h.induct (fun i => ∀ a, prefixUnion f i a → compact w C a) (by fm)
    (fun _ pa => h.prefixUnique (h.prefixZero f) pa ▸ h.emptyCompact C) ?_ i ni a p
  intro j k nj jk ih a pa
  obtain ⟨b,jb⟩ := ff.val nj
  obtain ⟨c,hc⟩ := h.sep a (fun t => ∃ i b, e i j ∧ G f i b ∧ e t b) (by fm)
  have pc : prefixUnion f j c := by
    intro t
    exact (hc t).trans (and_iff_right_of_imp fun ⟨i,v,ij,iv,tv⟩ =>
      (pa _).mpr ⟨i,v,(jk _).mpr (.inl ij),iv,tv⟩)
  obtain ⟨d,hd⟩ := h.union c b
  exact h.prefixUnique (prefixNext ff jk pc jb hd) pa ▸
    h.compactJoin (ih _ pc) (ff.typed jb).2 hd

theorem compactRead (lm : law z w (bor w C) m) (ff : fn f (N w) (compact w C))
    (ua : unionSeq w f a) (ar : G m a r) (x : V) (xr : e x r) :
    ∃ K s, compact w C K ∧ sub K a ∧ G m K s ∧ e x s := by
  have fb := ff.toRange fun _ t => h.compactBorel t
  obtain ⟨g,fg,pg⟩ := h.prefixes (h.borelField C) lm.1 lm.2.1 fb
  have ug : unionSeq w g a := by
    intro t
    rw [ua]
    constructor
    · rintro ⟨i,b,ni,ib,tb⟩
      obtain ⟨j,nj,ij⟩ := h.next ni
      obtain ⟨c,jc⟩ := fg.val nj
      exact ⟨j,c,nj,jc,(((pg _ _).mp jc).2 t).mpr ⟨i,b,(ij _).mpr (.inr rfl),ib,tb⟩⟩
    · rintro ⟨i,b,ni,ib,tb⟩
      obtain ⟨j,c,ji,jc,tc⟩ := (((pg _ _).mp ib).2 t).mp tb
      exact ⟨j,c,h.natSub ni _ ji,jc,tc⟩
  have gr : growing g := by
    intro i j b c ij ib jc t tb
    obtain ⟨k,d,ki,kd,td⟩ := (((pg _ _).mp ib).2 t).mp tb
    exact (((pg _ _).mp jc).2 t).mpr ⟨k,d,h.transNat (fg.typed jc).1 _ ij _ ki,kd,td⟩
  obtain ⟨i,K,s,ik,ks,xs⟩ := (lm.2.2.2 _ _ _ fg ug ar gr x).mp xr
  obtain ⟨ni,pk⟩ := (pg _ _).mp ik
  exact ⟨K,s,h.compactPartial ff ni pk,fun t tk => (ug _).mpr ⟨i,K,ni,ik,tk⟩,ks,xs⟩

theorem innerMax (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (lm : law z w (bor w C) m) (br : brackets m A r)
    (ax : G m a x) (hi : ∀ K s, compact w C K → sub K A → G m K s → sub s x) :
    sub r x := by
  obtain ⟨b,c,rb,_,bA,_⟩ := br
  have F := h.borelField C
  obtain ⟨d,dd,bd⟩ := F.compl b (lm.1.typed rb).1
  obtain ⟨y,dy⟩ := lm.1.val dd
  obtain ⟨t,ct⟩ := lm.1.val F.full
  have cx := (lm.1.typed ax).2
  have cy := (lm.1.typed dy).2
  obtain ⟨s,ps,_⟩ := h.plusExists cx cy
  apply h.cashCancel (lm.1.typed rb).2 cx cy (complementAdd F lm rb dy ct bd) ps
  by_contra no
  obtain ⟨i,j,p,q,ni,nj,ip,jq,pq⟩ := h.upperOffers cx cy (lm.1.typed ct).2 ps no
  rcases h.compactDichotomy ad cantor lm A p q (lt_of_le_of_lt (Q.nonneg i) ip)
    (lt_of_le_of_lt (Q.nonneg j) jq) ct pq with ⟨K,r,ck,ka,kr,ge⟩|⟨K,r,ck,kd,kr,ge⟩
  · exact ni (G.liftSub (hi _ _ ck ka kr) (ge i ip))
  · have subd : sub K d := fun t tk => (bd t).mpr ⟨ck.1 t tk,fun tb => kd _ tk (bA _ tb)⟩
    exact nj (G.liftSub (h.lawMono F lm kr dy subd) (ge j jq))

theorem exhaust (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (lm : law z w (bor w C) m) (br : brackets m A r) :
    ∃ f a, fn f (N w) (compact w C) ∧ unionSeq w f a ∧ sub a A ∧ G m a r := by
  obtain ⟨f,ff,inc,full⟩ := h.compactSequence ad cantor lm A
  have F := h.borelField C
  obtain ⟨a,da,ua⟩ := F.unions f (ff.toRange fun _ k => h.compactBorel k)
  obtain ⟨x,ax⟩ := lm.1.val da
  have aa : sub a A := by
    intro t ta
    obtain ⟨i,b,_,ib,bt⟩ := (ua _).mp ta
    exact inc i b ib _ bt
  have rx := h.innerMax ad cantor lm br ax (by
    intro K s ck ka ks
    apply h.compareCuts (lm.1.typed ks).2 (lm.1.typed ax).2
    intro p ps
    obtain ⟨i,b,s,ib,bs,sg⟩ := full _ _ ⟨K,s,ck,ka,ks,ps⟩
    have bb : sub b a := fun _ t => (ua _).mpr ⟨i,b,(ff.typed ib).1,ib,t⟩
    exact G.liftSub (h.lawMono F lm bs ax bb) sg)
  obtain ⟨_,b,_,mb,_,Ab⟩ := br
  have eq := h.antisymm (h.lawMono F lm ax mb (aa.trans Ab)) rx
  exact ⟨f,a,ff,ua,aa,eq ▸ ax⟩

theorem rawInnerRegular (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (lm : law z w (bor w C) m) (br : brackets m A r) (x : V) (xr : e x r) :
    ∃ K s, compact w C K ∧ sub K A ∧ G m K s ∧ e x s := by
  obtain ⟨f,a,ff,ua,aa,ar⟩ := h.exhaust ad cantor lm br
  obtain ⟨K,s,ck,ka,ks,xs⟩ := h.compactRead lm ff ua ar _ xr
  exact ⟨K,s,ck,ka.trans aa,ks,xs⟩
end ZF
end IU842
