import Words621
open IU16410
namespace IU621
universe u

def UniqueWord (M : Sets.{u}) (a t : M.obj) : Prop :=
  Word M a t ∧ ∀ r, Word M a r → r = t

variable {M : Sets.{u}} {a b c d x y z t r n u' v m p q : M.obj}

theorem ZF.uniqueWordDef (h : ZF M) : D2 M (UniqueWord M) := by
  intro C a t ha ht
  unfold UniqueWord
  refine Ctx.conj (h.wordDef _ _ _ ha ht) ?_
  apply Ctx.all
  exact Ctx.imp (h.wordDef _ _ _ (Ctx.lift ha) C.head) (Ctx.eq C.head (Ctx.lift ht))

theorem ZF.natCases (h : ZF M) (hn : M.mem n M.omega) :
    n = M.empty ∨ ∃ j, M.mem j M.omega ∧ n = M.succ j := by
  have d : D1 M (fun n => n = M.empty ∨ ∃ j, M.mem j M.omega ∧ n = M.succ j) := by
    intro C n hn
    refine Ctx.disj (Ctx.eq hn (C.const _)) ?_
    apply Ctx.ex
    exact Ctx.conj (Ctx.mem C.head (Ctx.const _ _)) (h.succDef _ _ _ C.head (Ctx.lift hn))
  exact h.induct d (.inl rfl) (fun _ e _ => .inr ⟨_,e,rfl⟩) _ hn

theorem Drops.det (d : Drops M u' v) (h : ZF M) (e : Drops M u' y)
    (hv : M.mem v (Cantor M)) (hy : M.mem y (Cantor M))
    (bit : M.mem M.empty v ↔ M.mem M.empty y) : v = y := by
  apply h.ext
  intro i
  by_cases hi : M.mem i M.omega
  · rcases h.natCases hi with rfl|⟨j,hj,rfl⟩
    · exact bit
    · have aux {b} (t : Drops M u' b) : M.mem j u' ↔ M.mem (M.succ j) b := by
        refine (t j hj).trans ⟨?_,fun a => ⟨_,rfl,a⟩⟩
        rintro ⟨_,rfl,a⟩
        exact a
      exact (aux d).symm.trans (aux e)
  · exact iff_of_false (fun f => hi ((h.power _ _).mp hv _ f))
      (fun f => hi ((h.power _ _).mp hy _ f))

theorem UniqueWord.step (old : UniqueWord M a (M.ordered u' m)) (h : ZF M)
    (ha : M.mem a M.omega) (hm : M.mem m M.omega) (hv : M.mem v (Cantor M))
    (drop : Drops M u' v) (key : BitKey M a b v) : UniqueWord M b (M.ordered v m) := by
  refine ⟨old.1.prepend ⟨ha,u',v,m,hv,hm,rfl,rfl,drop,key⟩,?_⟩
  intro r wr
  rcases h.wordCases wr with ⟨_,hj,tj,_⟩|⟨x,t,w,hx,y,z,j,hz,_,rfl,rfl,dr,k⟩
  · exact (key.odd h hj tj).elim
  · obtain ⟨rfl,bit⟩ := key.unique h ha hx k
    obtain ⟨rfl,rfl⟩ := h.ordered_inj (old.2 _ w)
    rw [drop.det h dr hv hz bit]

theorem ZF.wordTotal (h : ZF M) (hn : M.mem n M.omega) (hm : M.mem m M.omega)
    (sub : M.sub v n) :
    ∃ a t, M.mem a M.omega ∧ t = M.ordered v m ∧ UniqueWord M a t := by
  let P := fun n => ∀ v, M.sub v n →
    ∃ a t, M.mem a M.omega ∧ t = M.ordered v m ∧ UniqueWord M a t
  have dp : D1 M P := by
    intro C n hn
    unfold P Sets.sub
    apply Ctx.all
    apply Ctx.imp
    · apply Ctx.all
      exact Ctx.imp (Ctx.mem C.next.head (Ctx.lift C.head))
        (Ctx.mem C.next.head (Ctx.lift (Ctx.lift hn)))
    · apply Ctx.ex
      apply Ctx.ex
      have a := Ctx.lift C.next.head
      have t := C.next.next.head
      exact Ctx.conj (Ctx.mem a (Ctx.const _ _))
        (Ctx.conj (Ctx.orderedEq h t (Ctx.lift (Ctx.lift C.head)) (Ctx.const _ m))
          (h.uniqueWordDef _ _ _ a t))
  have base : P M.empty := by
    intro v hv
    have eq := h.ext v M.empty (fun i => ⟨hv i,fun e => (h.empty _ e).elim⟩)
    subst v
    obtain ⟨a,ha,mt⟩ := h.twiceTotal m hm
    have sd : Seed M a (M.ordered M.empty m) := ⟨m,hm,mt,rfl⟩
    refine ⟨a,_,ha,rfl,sd.word,?_⟩
    intro r w
    rcases h.wordCases w with ⟨j,_,jt,rfl⟩|⟨_,_,_,_,_,_,_,_,_,_,_,_,k⟩
    · rw [(h.twiceCompare hm mt jt).1.mpr rfl]
    · exact (k.odd h hm mt).elim
  have step (n) (hn : M.mem n M.omega) (ih : P n) : P (M.succ n) := by
    intro v sv
    have hv : M.mem v (Cantor M) := (h.power _ _).mpr (fun _ e => h.omegaTrans _ (h.next hn) _ (sv _ e))
    have dd : D1 M (fun j => ∃ w, w = M.succ j ∧ M.mem w v) := by
      intro C j hj
      apply Ctx.ex
      exact Ctx.conj (h.succDef _ _ _ (Ctx.lift hj) C.head) (Ctx.mem C.head (Ctx.const _ _))
    obtain ⟨u,hu⟩ := h.sep M.omega dd
    have drop : Drops M u v :=
      fun j hj => (hu _).trans ⟨And.right,fun e => ⟨hj,e⟩⟩
    have su : M.sub u n := by
      intro j hj
      obtain ⟨_,_,rfl,hv'⟩ := (hu j).mp hj
      have js : M.mem j (M.succ j) := h.succMem.mpr (.inr rfl)
      rcases h.succMem.mp (sv _ hv') with f|f
      · exact h.natTrans hn _ f _ js
      · exact f ▸ js
    obtain ⟨a,_,ha,rfl,wa⟩ := ih _ su
    obtain ⟨b,k⟩ := h.key ha v
    exact ⟨b,_,k.1,rfl,wa.step h ha hm hv drop k⟩
  exact h.induct dp base step _ hn _ sub

theorem ZF.wordList (h : ZF M) (cl : EClass M M.empty a)
    (prod : Product M a M.omega p) :
    ∃ l, M.Map l M.omega p ∧ M.Onto l M.omega p := by
  let d := M.ordered M.empty M.empty
  have hd : M.mem d p := (prod.pair h).mpr
    ⟨(cl _).mpr ⟨h.emptyReal,_,h.zero,fun _ _ _ => Iff.rfl⟩,h.zero⟩
  let R := fun i t => UniqueWord M i t ∨ (¬ (∃ r, M.mem r p ∧ UniqueWord M i r)) ∧ t = d
  have dr : D2 M R := by
    intro C i t hi ht
    unfold R
    refine Ctx.disj (h.uniqueWordDef _ _ _ hi ht) (Ctx.conj (Ctx.neg ?_) (Ctx.eq ht (C.const _)))
    apply Ctx.ex
    exact Ctx.conj (Ctx.mem C.head (Ctx.const _ _)) (h.uniqueWordDef _ _ _ (Ctx.lift hi) C.head)
  obtain ⟨l,ml,ev⟩ := h.graph M.omega p dr (by
    intro i _
    by_cases e : ∃ r, M.mem r p ∧ UniqueWord M i r
    · obtain ⟨r,hr,w⟩ := e
      refine ⟨r,hr,.inl w,?_⟩
      rintro z _ (u|⟨no,_⟩)
      · exact w.2 _ u.1
      · exact (no ⟨r,hr,w⟩).elim
    · refine ⟨d,hd,.inr ⟨e,rfl⟩,?_⟩
      rintro z hz (u|⟨_,e⟩)
      · exact (e ⟨z,hz,u⟩).elim
      · exact e)
  refine ⟨l,ml,?_⟩
  intro t ht
  obtain ⟨v,m,hv,hm,rfl⟩ := (prod t).mp ht
  obtain ⟨rv,n,hn,tail⟩ := (cl v).mp hv
  have sv : M.sub v n := by
    intro j hj
    exact Classical.byContradiction fun no =>
      h.empty _ ((tail j ((h.power _ _).mp rv _ hj) no).mpr hj)
  obtain ⟨i,_,hi,rfl,w⟩ := h.wordTotal hn hm sv
  exact ⟨i,hi,w.2 _ ((ev i hi).resolve_right (fun no => no.1 ⟨_,ht,w⟩)).1⟩

end IU621
