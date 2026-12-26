import Perfect621
open IU16410
namespace IU621
universe u

def Weave (M : Sets.{u}) (x a b : M.obj) : Prop :=
  ∀ i, M.mem i M.omega → ∀ j, Twice M i j →
    (M.mem i a ↔ M.mem j x) ∧ (M.mem i b ↔ ∃ w, w = M.succ j ∧ M.mem w x)

variable {M : Sets.{u}} {x y a b c d n m i j k t P : M.obj}

theorem ZF.weaveDef (h : ZF M) : D3 M (Weave M) := by
  intro C x a b hx ha hb
  unfold Weave
  apply Ctx.all
  refine Ctx.imp (Ctx.mem C.head (Ctx.const _ _)) ?_
  apply Ctx.all
  have i := Ctx.lift C.head
  have j := C.next.head
  have x := Ctx.lift (Ctx.lift hx)
  refine Ctx.imp (h.twiceDef _ _ _ i j)
    (Ctx.conj (Ctx.iff (Ctx.mem i (Ctx.lift (Ctx.lift ha))) (Ctx.mem j x))
      (Ctx.iff (Ctx.mem i (Ctx.lift (Ctx.lift hb))) ?_))
  apply Ctx.ex
  exact Ctx.conj (h.succDef _ _ _ (Ctx.lift j) C.next.next.head)
    (Ctx.mem C.next.next.head (Ctx.lift x))

theorem Weave.read (u : Weave M x a b) (hi : M.mem i M.omega) (t : Twice M i j) :
    (M.mem i a ↔ M.mem j x) ∧ (M.mem i b ↔ M.mem (M.succ j) x) := by
  obtain ⟨p,q⟩ := u i hi j t
  refine ⟨p,q.trans ⟨?_,fun e => ⟨_,rfl,e⟩⟩⟩
  rintro ⟨_,rfl,e⟩
  exact e

theorem ZF.parity (h : ZF M) (hn : M.mem n M.omega) :
    ∃ i j, M.mem i M.omega ∧ Twice M i j ∧ (n = j ∨ n = M.succ j) := by
  have dp : D1 M (fun n => ∃ i j, M.mem i M.omega ∧ Twice M i j ∧
      (n = j ∨ n = M.succ j)) := by
    intro C n hn
    apply Ctx.ex
    apply Ctx.ex
    have i := Ctx.lift C.head
    have j := C.next.head
    have v := Ctx.lift (Ctx.lift hn)
    exact Ctx.conj (Ctx.mem i (Ctx.const _ _)) (Ctx.conj (h.twiceDef _ _ _ i j)
      (Ctx.disj (Ctx.eq v j) (h.succDef _ _ _ j v)))
  apply h.induct dp ⟨_,_,h.zero,twiceZero M,.inl rfl⟩ _ n hn
  rintro l _ ⟨i,j,hi,t,(rfl|rfl)⟩
  · exact ⟨_,_,hi,t,.inr rfl⟩
  · exact ⟨_,_,h.next hi,t.succ,.inl rfl⟩

theorem ZF.twiceLower (h : ZF M) (hi : M.mem i M.omega) (t : Twice M i j) :
    i = j ∨ M.mem i j := by
  have dp : D1 M (fun i => ∀ j, Twice M i j → i = j ∨ M.mem i j) := by
    intro C i v
    apply Ctx.all
    exact Ctx.imp (h.twiceDef _ _ _ (Ctx.lift v) C.head)
      (Ctx.disj (Ctx.eq (Ctx.lift v) C.head) (Ctx.mem (Ctx.lift v) C.head))
  apply h.induct dp _ _ _ hi _ t
  · intro j u
    exact .inl ((h.twiceCompare h.zero (twiceZero M) u).1.mp rfl)
  · intro i hi ih j tj
    obtain ⟨k,hk,tk⟩ := h.twiceTotal _ hi
    rw [(h.twiceCompare (h.next hi) tj tk.succ).1.mp rfl]
    have le := (h.succMem (x := i) (a := k)).mpr (ih k tk).symm
    exact .inr (h.succMem.mpr (h.succLe (h.next hk) le).symm)

theorem ZF.twiceUpper (h : ZF M) (hn : M.mem n M.omega) (tn : Twice M n m)
    (hi : M.mem i n) (ti : Twice M i j) : M.mem j m ∧ M.mem (M.succ j) m := by
  let T := fun n => ∀ m, Twice M n m → M.mem i n →
    M.mem j m ∧ ∃ k, k = M.succ j ∧ M.mem k m
  have dp : D1 M T := by
    intro C n v
    unfold T
    apply Ctx.all
    refine Ctx.imp (h.twiceDef _ _ _ (Ctx.lift v) C.head)
      (Ctx.imp (Ctx.mem (Ctx.const _ _) (Ctx.lift v))
        (Ctx.conj (Ctx.mem (Ctx.const _ _) C.head) ?_))
    apply Ctx.ex
    exact Ctx.conj (h.succDef _ _ _ (Ctx.const _ _) C.next.head)
      (Ctx.mem C.next.head (Ctx.lift C.head))
  have step (l) (hl : M.mem l M.omega) (ih : T l) : T (M.succ l) := by
    intro m tm il
    obtain ⟨k,_,tk⟩ := h.twiceTotal _ hl
    rw [(h.twiceCompare (h.next hl) tm tk.succ).1.mp rfl]
    rcases h.succMem.mp il with p|rfl
    · obtain ⟨e,_,rfl,f⟩ := ih _ tk p
      exact ⟨h.succMem.mpr (.inl (h.succMem.mpr (.inl e))),_,rfl,
        h.succMem.mpr (.inl (h.succMem.mpr (.inl f)))⟩
    · rw [(h.twiceCompare hl ti tk).1.mp rfl]
      exact ⟨h.succMem.mpr (.inl (h.succMem.mpr (.inr rfl))),_,rfl,h.succMem.mpr (.inr rfl)⟩
  obtain ⟨e,_,rfl,f⟩ := h.induct dp (fun _ _ v => (h.empty _ v).elim) step _ hn _ tn hi
  exact ⟨e,f⟩

theorem ZF.unweave (h : ZF M) (x : M.obj) :
    ∃ a b, M.mem a (Cantor M) ∧ M.mem b (Cantor M) ∧ Weave M x a b := by
  have da : D1 M (fun i => ∃ j, Twice M i j ∧ M.mem j x) := by
    intro C i hi
    apply Ctx.ex
    exact Ctx.conj (h.twiceDef _ _ _ (Ctx.lift hi) C.head) (Ctx.mem C.head (Ctx.const _ _))
  have db : D1 M (fun i => ∃ j, Twice M i j ∧ ∃ w, w = M.succ j ∧ M.mem w x) := by
    intro C i hi
    apply Ctx.ex
    refine Ctx.conj (h.twiceDef _ _ _ (Ctx.lift hi) C.head) ?_
    apply Ctx.ex
    exact Ctx.conj (h.succDef _ _ _ (Ctx.lift C.head) C.next.head)
      (Ctx.mem C.next.head (Ctx.const _ _))
  obtain ⟨a,ha⟩ := h.sep M.omega da
  obtain ⟨b,hb⟩ := h.sep M.omega db
  refine ⟨a,b,(h.power _ _).mpr (fun _ e => ((ha _).mp e).1),
    (h.power _ _).mpr (fun _ e => ((hb _).mp e).1),?_⟩
  intro i hi j t
  rw [ha,hb]
  refine ⟨⟨?_,fun e => ⟨hi,j,t,e⟩⟩,⟨?_,fun e => ⟨hi,j,t,e⟩⟩⟩
  · rintro ⟨_,_,u,e⟩
    rw [(h.twiceCompare hi t u).1.mp rfl]
    exact e
  · rintro ⟨_,_,u,e⟩
    rw [(h.twiceCompare hi t u).1.mp rfl]
    exact e

theorem ZF.weave (h : ZF M) (a b : M.obj) : ∃ x, M.mem x (Cantor M) ∧ Weave M x a b := by
  let T := fun j => DigitAt M a j ∨ ∃ k, DigitAt M b k ∧ j = M.succ k
  have dp : D1 M T := by
    intro C j hj
    unfold T
    refine Ctx.disj (h.digitAtDef _ _ _ (C.const _) hj) ?_
    apply Ctx.ex
    exact Ctx.conj (h.digitAtDef _ _ _ (Ctx.const _ _) C.head)
      (h.succDef _ _ _ C.head (Ctx.lift hj))
  obtain ⟨x,hx⟩ := h.sep M.omega dp
  refine ⟨x,(h.power _ _).mpr (fun _ e => ((hx _).mp e).1),?_⟩
  intro i hi j t
  have hj := h.twiceMem hi t
  refine ⟨⟨fun e => (hx _).mpr ⟨hj,.inl ⟨i,hi,e,t⟩⟩,?_⟩,
    ⟨fun e => ⟨_,rfl,(hx _).mpr ⟨h.next hj,.inr ⟨j,⟨i,hi,e,t⟩,rfl⟩⟩⟩,?_⟩⟩
  · intro e
    rcases ((hx _).mp e).2 with ⟨k,_,u,v⟩|⟨_,⟨_,_,_,v⟩,eq⟩
    · rw [(h.twiceCompare hi t v).1.mpr rfl]
      exact u
    · exact ((h.twiceCompare hi t v).2 eq).elim
  · rintro ⟨_,rfl,e⟩
    rcases ((hx _).mp e).2 with ⟨_,hk,_,v⟩|⟨_,⟨_,_,u,v⟩,eq⟩
    · exact ((h.twiceCompare hk v t).2 rfl).elim
    · rw [(h.twiceCompare hi t v).1.mpr (h.succInj eq)]
      exact u

theorem Weave.parts (u : Weave M x a b) (v : Weave M y c d) (h : ZF M)
    (hn : M.mem n M.omega) (t : Twice M n m) (e : Near M x m y) :
    Near M a n c ∧ Near M b n d := by
  have pair (i) (hi : M.mem i n) : (M.mem i a ↔ M.mem i c) ∧ (M.mem i b ↔ M.mem i d) := by
    have iw := h.omegaTrans _ hn _ hi
    obtain ⟨j,_,tj⟩ := h.twiceTotal _ iw
    obtain ⟨p,q⟩ := h.twiceUpper hn t hi tj
    obtain ⟨la,lb⟩ := u.read iw tj
    obtain ⟨lc,ld⟩ := v.read iw tj
    exact ⟨la.trans ((e _ p).trans lc.symm),lb.trans ((e _ q).trans ld.symm)⟩
  exact ⟨fun i hi => (pair i hi).1,fun i hi => (pair i hi).2⟩

theorem Weave.whole (u : Weave M x a b) (v : Weave M y c d) (h : ZF M)
    (hn : M.mem n M.omega) (ac : Near M a n c) (bd : Near M b n d) : Near M x n y := by
  intro k hk
  obtain ⟨i,j,hi,t,s⟩ := h.parity (h.omegaTrans _ hn _ hk)
  have jn : M.mem j n := by
    rcases s with rfl|rfl
    · exact hk
    · exact h.natTrans hn _ hk _ (h.succMem.mpr (.inr rfl))
  have il := (h.twiceLower hi t).elim (fun e => e.symm ▸ jn) (h.natTrans hn _ jn _)
  obtain ⟨la,lb⟩ := u.read hi t
  obtain ⟨lc,ld⟩ := v.read hi t
  rcases s with rfl|rfl
  · exact la.symm.trans ((ac _ il).trans lc)
  · exact lb.symm.trans ((bd _ il).trans ld)

theorem Weave.det (u : Weave M x a b) (v : Weave M x c d) (h : ZF M)
    (ha : M.mem a (Cantor M)) (hb : M.mem b (Cantor M))
    (hc : M.mem c (Cantor M)) (hd : M.mem d (Cantor M)) : a = c ∧ b = d := by
  have e (i) (hi : M.mem i M.omega) : (M.mem i a ↔ M.mem i c) ∧ (M.mem i b ↔ M.mem i d) := by
    obtain ⟨_,_,t⟩ := h.twiceTotal i hi
    exact ⟨(u.read hi t).1.trans (v.read hi t).1.symm,(u.read hi t).2.trans (v.read hi t).2.symm⟩
  exact ⟨h.realExt ha hc (fun i hi => (e i hi).1),h.realExt hb hd (fun i hi => (e i hi).2)⟩

end IU621
