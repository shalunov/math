import Charts621
open IU16410
namespace IU621
universe u

/-- Finite masks are exactly the members of the zero E₀-class.
The coding below enumerates (mask, natural number) pairs in ZF.
Even codes start with the empty mask. Two odd codes for each previous
code prepend respectively a zero or a one to the old mask. -/
def BitKey (M : Sets.{u}) (a b v : M.obj) : Prop :=
  M.mem b M.omega ∧ ∃ c d e, Twice M a c ∧
    ((M.mem M.empty v ∧ d = M.succ c) ∨ (¬ M.mem M.empty v ∧ d = c)) ∧
    Twice M d e ∧ b = M.succ e

def Drops (M : Sets.{u}) (u v : M.obj) : Prop :=
  ∀ j, M.mem j M.omega → (M.mem j u ↔ ∃ w, w = M.succ j ∧ M.mem w v)

def Seed (M : Sets.{u}) (a t : M.obj) : Prop :=
  ∃ m, M.mem m M.omega ∧ Twice M m a ∧ t = M.ordered M.empty m

def Prepend (M : Sets.{u}) (a t b r : M.obj) : Prop :=
  M.mem a M.omega ∧ ∃ u v m, M.mem v (Cantor M) ∧ M.mem m M.omega ∧
    t = M.ordered u m ∧ r = M.ordered v m ∧ Drops M u v ∧ BitKey M a b v

def Stable (M : Sets.{u}) (s : M.obj) : Prop :=
  (∀ a t, Seed M a t → M.atPair s a t) ∧
    ∀ a t b r, M.atPair s a t → Prepend M a t b r → M.atPair s b r

def Word (M : Sets.{u}) (a t : M.obj) : Prop :=
  ∀ s, Stable M s → M.atPair s a t

variable {M : Sets.{u}} {a b c d e x y z t r n u' v m p q : M.obj}

theorem ZF.keyDef (h : ZF M) : D3 M (BitKey M) := by
  intro C a b v ha hb hv
  unfold BitKey
  refine Ctx.conj (Ctx.mem hb (C.const _)) ?_
  apply Ctx.ex
  apply Ctx.ex
  apply Ctx.ex
  have c := Ctx.lift (Ctx.lift C.head)
  have d := Ctx.lift C.next.head
  have e := C.next.next.head
  have bit := Ctx.mem (Ctx.const _ M.empty) (Ctx.lift (Ctx.lift (Ctx.lift hv)))
  exact Ctx.conj (h.twiceDef _ _ _ (Ctx.lift (Ctx.lift (Ctx.lift ha))) c)
    (Ctx.conj (Ctx.disj (Ctx.conj bit (h.succDef _ _ _ c d))
      (Ctx.conj (Ctx.neg bit) (Ctx.eq d c))) (Ctx.conj (h.twiceDef _ _ _ d e)
        (h.succDef _ _ _ e (Ctx.lift (Ctx.lift (Ctx.lift hb))))))

theorem ZF.dropsDef (h : ZF M) : D2 M (Drops M) := by
  intro C x y hx hy
  unfold Drops
  apply Ctx.all
  refine Ctx.imp (Ctx.mem C.head (Ctx.const _ _)) (Ctx.iff (Ctx.mem C.head (Ctx.lift hx)) ?_)
  apply Ctx.ex
  exact Ctx.conj (h.succDef _ _ _ (Ctx.lift C.head) C.next.head)
    (Ctx.mem C.next.head (Ctx.lift (Ctx.lift hy)))

theorem ZF.seedDef (h : ZF M) : D2 M (Seed M) := by
  intro C a t ha ht
  unfold Seed
  apply Ctx.ex
  exact Ctx.conj (Ctx.mem C.head (Ctx.const _ _))
    (Ctx.conj (h.twiceDef _ _ _ C.head (Ctx.lift ha))
      (Ctx.orderedEq h (Ctx.lift ht) (Ctx.const _ M.empty) C.head))

theorem ZF.preDef (h : ZF M) (C : Ctx M) (a t b r : C.env → M.obj)
    (ha : C.Var a) (ht : C.Var t) (hb : C.Var b) (hr : C.Var r) :
    C.Pred (fun z => Prepend M (a z) (t z) (b z) (r z)) := by
  unfold Prepend
  refine Ctx.conj (Ctx.mem ha (C.const _)) ?_
  apply Ctx.ex
  apply Ctx.ex
  apply Ctx.ex
  have u := Ctx.lift (Ctx.lift C.head)
  have v := Ctx.lift C.next.head
  have m := C.next.next.head
  exact Ctx.conj (Ctx.mem v (Ctx.const _ _)) (Ctx.conj (Ctx.mem m (Ctx.const _ _))
    (Ctx.conj (Ctx.orderedEq h (Ctx.lift (Ctx.lift (Ctx.lift ht))) u m)
      (Ctx.conj (Ctx.orderedEq h (Ctx.lift (Ctx.lift (Ctx.lift hr))) v m)
        (Ctx.conj (h.dropsDef _ _ _ u v) (h.keyDef _ _ _ _
          (Ctx.lift (Ctx.lift (Ctx.lift ha))) (Ctx.lift (Ctx.lift (Ctx.lift hb))) v)))))

theorem ZF.stableDef (h : ZF M) : D1 M (Stable M) := by
  intro C s hs
  unfold Stable
  apply Ctx.conj
  · apply Ctx.all
    apply Ctx.all
    exact Ctx.imp (h.seedDef _ _ _ (Ctx.lift C.head) C.next.head)
      (Ctx.edge h (Ctx.lift (Ctx.lift hs)) (Ctx.lift C.head) C.next.head)
  · apply Ctx.all
    apply Ctx.all
    apply Ctx.all
    apply Ctx.all
    have S := Ctx.lift (Ctx.lift (Ctx.lift (Ctx.lift hs)))
    have a := Ctx.lift (Ctx.lift (Ctx.lift C.head))
    have t := Ctx.lift (Ctx.lift C.next.head)
    have b := Ctx.lift C.next.next.head
    have r := C.next.next.next.head
    exact Ctx.imp (Ctx.edge h S a t)
      (Ctx.imp (h.preDef _ _ _ _ _ a t b r) (Ctx.edge h S b r))

theorem ZF.wordDef (h : ZF M) : D2 M (Word M) := by
  intro C a t ha ht
  unfold Word
  apply Ctx.all
  exact Ctx.imp (h.stableDef _ _ C.head)
    (Ctx.edge h C.head (Ctx.lift ha) (Ctx.lift ht))

theorem Seed.word (e : Seed M a t) : Word M a t := fun _ st => st.1 _ _ e
theorem Word.prepend (w : Word M a t) (p : Prepend M a t b r) : Word M b r :=
  fun s st => st.2 _ _ _ _ (w s st) p

theorem ZF.twiceMem (h : ZF M) (ha : M.mem a M.omega) (w : Twice M a b) :
    M.mem b M.omega := by
  obtain ⟨z,hz,tz⟩ := h.twiceTotal _ ha
  exact (h.twiceCompare ha tz w).1.mp rfl ▸ hz

theorem ZF.wordCases (h : ZF M) (w : Word M b r) :
    Seed M b r ∨ ∃ a t, Word M a t ∧ Prepend M a t b r := by
  let T := fun b r => Seed M b r ∨ ∃ a t, Word M a t ∧ Prepend M a t b r
  have dt : D2 M T := by
    intro C b r hb hr
    unfold T
    refine Ctx.disj (h.seedDef _ _ _ hb hr) ?_
    apply Ctx.ex
    apply Ctx.ex
    have a := Ctx.lift C.head
    have t := C.next.head
    exact Ctx.conj (h.wordDef _ _ _ a t)
      (h.preDef _ _ _ _ _ a t (Ctx.lift (Ctx.lift hb)) (Ctx.lift (Ctx.lift hr)))
  have d : D1 M (fun p => ∃ b r, p = M.ordered b r ∧ T b r) := by
    intro C p hp
    apply Ctx.ex
    apply Ctx.ex
    have b := Ctx.lift C.head
    have r := C.next.head
    exact Ctx.conj (Ctx.orderedEq h (Ctx.lift (Ctx.lift hp)) b r) (dt _ _ _ b r)
  obtain ⟨s,hs⟩ := h.sep (box M M.omega (box M (Cantor M) M.omega)) d
  have out {b r} (e : M.atPair s b r) : T b r := by
    obtain ⟨_,_,_,eq,u⟩ := (hs _).mp e
    obtain ⟨rfl,rfl⟩ := h.ordered_inj eq
    exact u
  have ins {b r} (e : T b r) : M.atPair s b r := by
    refine (hs _).mpr ⟨?_,b,r,rfl,e⟩
    rcases e with ⟨m,hm,tm,rfl⟩|⟨_,_,_,_,_,_,_,hv,hm,_,rfl,_,hb,_⟩
    · exact h.in_box (h.twiceMem hm tm) (h.in_box h.emptyReal hm)
    · exact h.in_box hb (h.in_box hv hm)
  have stable : Stable M s := by
    refine ⟨fun _ _ e => ins (.inl e),?_⟩
    intro a t b r e p
    have old : Word M a t := by
      rcases out e with u|⟨_,_,q,v⟩
      · exact u.word
      · exact q.prepend v
    exact ins (.inr ⟨a,t,old,p⟩)
  exact out (w s stable)

theorem ZF.key (h : ZF M) (ha : M.mem a M.omega) (v : M.obj) :
    ∃ b, BitKey M a b v := by
  obtain ⟨c,hc,tc⟩ := h.twiceTotal _ ha
  by_cases bit : M.mem M.empty v
  · obtain ⟨e,he,te⟩ := h.twiceTotal _ (h.next hc)
    exact ⟨_,h.next he,c,_,e,tc,.inl ⟨bit,rfl⟩,te,rfl⟩
  · obtain ⟨e,he,te⟩ := h.twiceTotal _ hc
    exact ⟨_,h.next he,c,_,e,tc,.inr ⟨bit,rfl⟩,te,rfl⟩

theorem BitKey.odd (key : BitKey M a b v) (h : ZF M) (hm : M.mem m M.omega)
    (tv : Twice M m b) : False := by
  obtain ⟨_,_,_,_,_,_,e,rfl⟩ := key
  exact (h.twiceCompare hm tv e).2 rfl

theorem BitKey.unique (key : BitKey M a b v) (h : ZF M) (ha : M.mem a M.omega)
    (hx : M.mem x M.omega) (key' : BitKey M x b y) :
    a = x ∧ (M.mem M.empty v ↔ M.mem M.empty y) := by
  obtain ⟨_,c,d,e,ca,bit,te,rfl⟩ := key
  obtain ⟨_,f,g,j,fx,bit',tj,eq⟩ := key'
  have hd : M.mem d M.omega :=
    bit.elim (fun b => b.2.symm ▸ h.next (h.twiceMem ha ca))
      (fun b => b.2.symm ▸ h.twiceMem ha ca)
  have same := (h.twiceCompare hd te tj).1.mpr (h.succInj eq)
  rcases bit with ⟨h₁,rfl⟩|⟨h₁,rfl⟩ <;> rcases bit' with ⟨h₂,rfl⟩|⟨h₂,rfl⟩
  · exact ⟨(h.twiceCompare ha ca fx).1.mpr (h.succInj same),iff_of_true h₁ h₂⟩
  · exact ((h.twiceCompare hx fx ca).2 same.symm).elim
  · exact ((h.twiceCompare ha ca fx).2 same).elim
  · exact ⟨(h.twiceCompare ha ca fx).1.mpr same,iff_of_false h₁ h₂⟩

end IU621
