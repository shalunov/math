import Cylinders621
open IU16410
namespace IU621
universe u
variable {M : Sets.{u}} {a b L N I x n f : M.obj}

theorem ZF.naturalChoice (h : ZF M) {R : M.obj → M.obj → Prop} (dr : D2 M R)
    (total : ∀ i, M.mem i M.omega → ∃ j, M.mem j M.omega ∧ R i j) :
    ∃ f, M.Map f M.omega M.omega ∧ ∀ i, M.mem i M.omega → R i (M.app f i) := by
  let First := fun i j => R i j ∧ ∀ k, M.mem k M.omega → R i k → j = k ∨ M.mem j k
  have d : D2 M First := by
    intro C i j hi hj
    unfold First
    refine Ctx.conj (dr _ _ _ hi hj) ?_
    apply Ctx.all
    exact Ctx.imp (Ctx.mem C.head (Ctx.const _ _))
      (Ctx.imp (dr _ _ _ (Ctx.lift hi) C.head)
        (Ctx.disj (Ctx.eq (Ctx.lift hj) C.head) (Ctx.mem (Ctx.lift hj) C.head)))
  obtain ⟨f,mf,e⟩ := h.graph M.omega M.omega d (by
    intro i hi
    obtain ⟨s,hs⟩ := h.sep M.omega (P := R i) (fun C _ v => dr _ _ _ (C.const _) v)
    obtain ⟨j,hj,u⟩ := total _ hi
    obtain ⟨k,hk,least⟩ := h.minOrd h.omegaOrd (fun _ e => ((hs _).mp e).1)
      ⟨_,(hs _).mpr ⟨hj,u⟩⟩
    obtain ⟨kw,kr⟩ := (hs _).mp hk
    refine ⟨_,kw,⟨kr,fun _ a b => least _ ((hs _).mpr ⟨a,b⟩)⟩,?_⟩
    rintro l hl ⟨lr,mn⟩
    exact (mn _ kw kr).elim id (fun e => (least _ ((hs _).mpr ⟨hl,lr⟩)).elim
      Eq.symm (fun v => (h.asym e v).elim)))
  exact ⟨f,mf,fun _ hi => (e _ hi).1⟩

theorem ZF.along (h : ZF M) (mf : M.Map f M.omega a) {T : M.obj → M.obj → Prop}
    (dt : D2 M T) (base : T M.empty (M.app f M.empty))
    (step : ∀ n, M.mem n M.omega → T n (M.app f n) → T (M.succ n) (M.app f (M.succ n))) :
    ∀ n, M.mem n M.omega → T n (M.app f n) := by
  have d : D1 M (fun n => ∀ v, M.atPair f n v → T n v) := by
    intro C n hn
    apply Ctx.all
    exact Ctx.imp (Ctx.edge h (Ctx.const _ _) (Ctx.lift hn) C.head)
      (dt _ _ _ (Ctx.lift hn) C.head)
  have rule (n) (hn : M.mem n M.omega) (v : T n (M.app f n)) :
      ∀ y, M.atPair f n y → T n y :=
    fun _ e => (h.map_eval mf e).2 ▸ v
  exact fun n hn => h.induct d (rule _ h.zero base) (fun i hi ih =>
    rule _ (h.next hi) (step i hi (ih _ (mf.2 _ hi).2))) n hn _ (mf.2 _ hn).2

def InStep (M : Sets.{u}) (L N I : M.obj) (B : M.obj → M.obj → Prop) (i j : M.obj) : Prop :=
  ∃ a b n m k l, M.atPair L i a ∧ M.atPair L j b ∧ M.atPair N i n ∧ M.atPair N j m ∧
    M.atPair I i k ∧ M.atPair I j l ∧ l = M.succ k ∧ M.mem n m ∧ Near M a n b ∧
    ∀ y, M.mem y (Cantor M) → Near M b m y → ¬ B k y

theorem ZF.inStepDef (h : ZF M) (L N I : M.obj) {B : M.obj → M.obj → Prop}
    (db : D2 M B) : D2 M (InStep M L N I B) := by
  intro C i j hi hj
  unfold InStep
  apply Ctx.ex
  apply Ctx.ex
  apply Ctx.ex
  apply Ctx.ex
  apply Ctx.ex
  apply Ctx.ex
  have i := Ctx.lift (Ctx.lift (Ctx.lift (Ctx.lift (Ctx.lift (Ctx.lift hi)))))
  have j := Ctx.lift (Ctx.lift (Ctx.lift (Ctx.lift (Ctx.lift (Ctx.lift hj)))))
  have a := Ctx.lift (Ctx.lift (Ctx.lift (Ctx.lift (Ctx.lift C.head))))
  have b := Ctx.lift (Ctx.lift (Ctx.lift (Ctx.lift C.next.head)))
  have n := Ctx.lift (Ctx.lift (Ctx.lift C.next.next.head))
  have m := Ctx.lift (Ctx.lift C.next.next.next.head)
  have k := Ctx.lift C.next.next.next.next.head
  have l := C.next.next.next.next.next.head
  refine Ctx.conj (Ctx.edge h (Ctx.const _ _) i a)
    (Ctx.conj (Ctx.edge h (Ctx.const _ _) j b)
      (Ctx.conj (Ctx.edge h (Ctx.const _ _) i n)
        (Ctx.conj (Ctx.edge h (Ctx.const _ _) j m)
          (Ctx.conj (Ctx.edge h (Ctx.const _ _) i k)
            (Ctx.conj (Ctx.edge h (Ctx.const _ _) j l)
              (Ctx.conj (h.succDef _ _ _ k l)
                (Ctx.conj (Ctx.mem n m) (Ctx.conj (nearDef M _ _ _ _ a n b) ?_))))))))
  apply Ctx.all
  have y := C.next.next.next.next.next.next.head
  exact Ctx.imp (Ctx.mem y (Ctx.const _ _))
    (Ctx.imp (nearDef _ _ _ _ _ (Ctx.lift b) (Ctx.lift m) y)
      (Ctx.neg (db _ _ _ (Ctx.lift k) y)))

theorem ZF.chainLimit (h : ZF M) (ml : M.Map L M.omega (Cantor M))
    (mn : M.Map N M.omega M.omega)
    (step : ∀ i, M.mem i M.omega → M.mem (M.app N i) (M.app N (M.succ i)) ∧
      Near M (M.app L i) (M.app N i) (M.app L (M.succ i))) :
    ∃ y, M.mem y (Cantor M) ∧ ∀ i, M.mem i M.omega → Near M (M.app L i) (M.app N i) y := by
  let T := fun j => ∃ i x n, M.atPair L i x ∧ M.atPair N i n ∧ M.mem j n ∧ M.mem j x
  have dt : D1 M T := by
    intro C j hj
    unfold T
    apply Ctx.ex
    apply Ctx.ex
    apply Ctx.ex
    have i := Ctx.lift (Ctx.lift C.head)
    have x := Ctx.lift C.next.head
    have n := C.next.next.head
    have v := Ctx.lift (Ctx.lift (Ctx.lift hj))
    exact Ctx.conj (Ctx.edge h (Ctx.const _ _) i x)
      (Ctx.conj (Ctx.edge h (Ctx.const _ _) i n) (Ctx.conj (Ctx.mem v n) (Ctx.mem v x)))
  obtain ⟨y,hy⟩ := h.sep M.omega dt
  have persist {i j k} (hi : M.mem i M.omega) (hk : M.mem k M.omega) (ik : M.mem i k)
      (ji : M.mem j (M.app N i)) :
      M.mem j (M.app N k) ∧ (M.mem j (M.app L i) ↔ M.mem j (M.app L k)) := by
    let P := fun k => M.mem i k → ∃ n x, M.atPair N k n ∧ M.atPair L k x ∧
      M.mem j n ∧ (M.mem j (M.app L i) ↔ M.mem j x)
    have dp : D1 M P := by
      intro C k v
      unfold P
      refine Ctx.imp (Ctx.mem (C.const _) v) ?_
      apply Ctx.ex
      apply Ctx.ex
      have u := Ctx.lift (Ctx.lift v)
      have n := Ctx.lift C.head
      have x := C.next.head
      exact Ctx.conj (Ctx.edge h (Ctx.const _ _) u n)
        (Ctx.conj (Ctx.edge h (Ctx.const _ _) u x) (Ctx.conj (Ctx.mem (Ctx.const _ _) n)
          (Ctx.iff (Ctx.mem (Ctx.const _ _) (Ctx.const _ _)) (Ctx.mem (Ctx.const _ _) x))))
    have st (l) (hl : M.mem l M.omega) (ih : P l) : P (M.succ l) := by
      intro il
      have old : M.mem j (M.app N l) ∧ (M.mem j (M.app L i) ↔ M.mem j (M.app L l)) := by
        rcases h.succMem.mp il with p|rfl
        · obtain ⟨n,x,e,u,v⟩ := ih p
          rw [(h.map_eval mn e).2,(h.map_eval ml u).2]
          exact v
        · exact ⟨ji,Iff.rfl⟩
      obtain ⟨lt,e⟩ := step l hl
      obtain ⟨nw,en⟩ := mn.2 _ (h.next hl)
      exact ⟨_,_,en,(ml.2 _ (h.next hl)).2,h.natTrans nw _ lt _ old.1,
        old.2.trans (e _ old.1)⟩
    obtain ⟨_,_,en,ex,v⟩ := h.induct dp (fun e => (h.empty _ e).elim) st _ hk ik
    rw [(h.map_eval mn en).2,(h.map_eval ml ex).2]
    exact v
  refine ⟨y,(h.power _ _).mpr (fun _ e => ((hy _).mp e).1),?_⟩
  intro i hi j ji
  refine ⟨fun m => (hy _).mpr ⟨(h.power _ _).mp (ml.2 _ hi).1 _ m,
    i,_,_,(ml.2 _ hi).2,(mn.2 _ hi).2,ji,m⟩,?_⟩
  intro e
  obtain ⟨_,k,x,n,ex,en,jn,jx⟩ := (hy _).mp e
  obtain ⟨hk,rfl⟩ := h.map_eval ml ex
  rw [← (h.map_eval mn en).2] at jn
  rcases h.omegaOrd.2.2 _ _ hi hk with rfl|lt|gt
  · exact jx
  · exact (persist hi hk lt ji).2.mpr jx
  · exact (persist hk hi gt jn).2.mp jx

end IU621
