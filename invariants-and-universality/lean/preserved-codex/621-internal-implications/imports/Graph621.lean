import ZF621
open IU16410

namespace IU621
universe u
variable {M : Sets.{u}} {a b c d x y z : M.obj}

theorem ZF.single (h : ZF M) (x y : M.obj) : M.mem y (M.singleton x) ↔ y = x := by
  simp [Sets.singleton,h.pair]

theorem ZF.ordered_inj (h : ZF M) (e : M.ordered a b = M.ordered c d) : a = c ∧ b = d := by
  have ac : a = c := by
    have he : M.mem (M.singleton a) (M.ordered c d) :=
      e ▸ (h.pair _ _ _).mpr (Or.inl rfl)
    rcases (h.pair _ _ _).mp he with e₁|e₁
    · exact ((h.single a c).mp (e₁.symm ▸ (h.single c c).mpr rfl)).symm
    · exact ((h.single a c).mp (e₁.symm ▸ (h.pair c d c).mpr (Or.inl rfl))).symm
  subst c
  have aux {r s : M.obj} (eq : M.ordered a r = M.ordered a s) : r = a ∨ r = s := by
    have hm : M.mem (M.pair a r) (M.ordered a s) :=
      eq ▸ (h.pair _ _ _).mpr (Or.inr rfl)
    have hr : M.mem r (M.pair a r) := (h.pair _ _ _).mpr (Or.inr rfl)
    rcases (h.pair _ _ _).mp hm with u | u
    · exact .inl ((h.single a r).mp (u ▸ hr))
    · exact (h.pair a s r).mp (u ▸ hr)
  refine ⟨rfl,?_⟩
  rcases aux e with e₁|e₁
  · rcases aux e.symm with e₂|e₂
    · exact e₁.trans e₂.symm
    · exact e₂.symm
  · exact e₁

theorem ZF.map_eval (h : ZF M) {f : M.obj} (hm : M.Map f a b)
    (hp : M.atPair f x y) : M.mem x a ∧ M.app f x = y := by
  obtain ⟨t,ht,e⟩ := hm.1 _ hp
  obtain ⟨rfl,e'⟩ := h.ordered_inj e
  exact ⟨ht,e'.symm⟩

theorem ZF.minOrd (h : ZF M) (ho : M.Ordinal a) (hb : M.sub b a)
    (ne : ∃ x, M.mem x b) :
    ∃ x, M.mem x b ∧ ∀ y, M.mem y b → x = y ∨ M.mem x y := by
  obtain ⟨y,hy⟩ := ne
  obtain ⟨x,hx,minimal⟩ := h.foundation b (fun e => h.empty y (e ▸ hy))
  refine ⟨x,hx,fun t ht => ?_⟩
  rcases ho.2.2 x t (hb _ hx) (hb _ ht) with g|g|g
  · exact .inl g
  · exact .inr g
  · exact (minimal _ g ht).elim

namespace Ctx
variable {C : Ctx M} {f g k : C.env → M.obj}

theorem pairEq (h : ZF M) (hk : C.Var k) (hf : C.Var f) (hg : C.Var g) :
    C.Pred (fun t => k t = M.pair (f t) (g t)) := by
  apply congr (P := fun t => ∀ x, M.mem x (k t) ↔ x = f t ∨ x = g t)
  · apply all
    exact iff (mem (head _) (lift hk))
      (disj (eq (head _) (lift hf)) (eq (head _) (lift hg)))
  · intro t
    exact ⟨fun a => h.ext _ _ (fun x => (a x).trans (h.pair _ _ _).symm),
      fun e x => by rw [e]; exact h.pair _ _ _⟩

theorem orderedEq (h : ZF M) (hk : C.Var k) (hf : C.Var f) (hg : C.Var g) :
    C.Pred (fun t => k t = M.ordered (f t) (g t)) := by
  apply congr (P := fun t => ∀ x, M.mem x (k t) ↔
    x = M.pair (f t) (f t) ∨ x = M.pair (f t) (g t))
  · apply all
    exact iff (mem (head _) (lift hk)) (disj (pairEq h (head _) (lift hf) (lift hf))
      (pairEq h (head _) (lift hf) (lift hg)))
  · intro t
    constructor
    · exact fun a => h.ext _ _ (fun x => (a x).trans (h.pair _ _ _).symm)
    · intro e x
      rw [e]
      exact h.pair _ _ _

theorem edge (h : ZF M) (hk : C.Var k) (hf : C.Var f) (hg : C.Var g) :
    C.Pred (fun t => M.atPair (k t) (f t) (g t)) := by
  apply congr (P := fun t => ∃ x, x = M.ordered (f t) (g t) ∧ M.mem x (k t))
  · apply ex
    exact conj (orderedEq h (head _) (lift hf) (lift hg)) (mem (head _) (lift hk))
  · intro t
    simp [Sets.atPair]

end Ctx

def D1 (M : Sets.{u}) (P : M.obj → Prop) : Prop :=
  ∀ (C : Ctx M) (x : C.env → M.obj), C.Var x → C.Pred (fun t => P (x t))

def D2 (M : Sets.{u}) (R : M.obj → M.obj → Prop) : Prop :=
  ∀ (C : Ctx M) (x y : C.env → M.obj), C.Var x → C.Var y →
    C.Pred (fun t => R (x t) (y t))

theorem ZF.sep (h : ZF M) (a : M.obj) {P : M.obj → Prop} (hp : D1 M P) :
    ∃ b, ∀ x, M.mem x b ↔ M.mem x a ∧ P x := by
  classical
  let C := Ctx.nil M
  obtain ⟨p,v,hv,hp⟩ := hp C.next _ (Ctx.head C)
  have cut (i : Nat) : ∃ (f : M.obj) (j : Nat),
      (j = 0 ∧ v i = Prod.fst) ∨ (j = i+1 ∧ ∀ x, v i (x,PUnit.unit) = f) := by
    rcases hv i with h | ⟨g,_,h⟩
    · exact ⟨M.empty,0,.inl ⟨rfl,h⟩⟩
    · exact ⟨g PUnit.unit,i+1,.inr ⟨rfl,fun x => by rw [h]⟩⟩
  let w := fun i => (cut i).choose
  let r := fun i => (cut i).choose_spec.choose
  obtain ⟨b,hb⟩ := h.separation (rename r p) w a
  refine ⟨b,fun x => (hb x).trans (and_congr_right fun _ => ?_)⟩
  refine Iff.trans (rename_iff M p r _ _ ?_) (hp (x,PUnit.unit))
  intro i
  change push x w (r i) = v i (x,PUnit.unit)
  rcases (cut i).choose_spec.choose_spec with ⟨he,hf⟩|⟨he,hf⟩
  · change r i = 0 at he
    rw [he,hf]
    rfl
  · change r i = i+1 at he
    rw [he]
    exact (hf x).symm

def join (M : Sets.{u}) (a b : M.obj) := M.sUnion (M.pair a b)
def box (M : Sets.{u}) (a b : M.obj) := M.power (M.power (join M a b))

theorem ZF.join_mem (h : ZF M) : M.mem x (join M a b) ↔ M.mem x a ∨ M.mem x b := by
  unfold join
  rw [h.union]
  constructor
  · rintro ⟨t,ht,hx⟩
    rcases (h.pair _ _ _).mp ht with rfl|rfl
    · exact .inl hx
    · exact .inr hx
  · rintro (hx|hx)
    · exact ⟨a,(h.pair _ _ _).mpr (.inl rfl),hx⟩
    · exact ⟨b,(h.pair _ _ _).mpr (.inr rfl),hx⟩

theorem ZF.in_box (h : ZF M) (hx : M.mem x a) (hy : M.mem y b) :
    M.mem (M.ordered x y) (box M a b) := by
  apply (h.power _ _).mpr
  intro t ht
  apply (h.power _ _).mpr
  intro z hz
  apply h.join_mem.mpr
  rcases (h.pair _ _ _).mp ht with rfl|rfl
  · rw [(h.single _ _).mp hz]
    exact .inl hx
  · rcases (h.pair _ _ _).mp hz with rfl|rfl
    · exact .inl hx
    · exact .inr hy

theorem ZF.graph (h : ZF M) (a b : M.obj) {R : M.obj → M.obj → Prop}
    (hr : D2 M R)
    (hu : ∀ x, M.mem x a → ∃ y, M.mem y b ∧ R x y ∧ ∀ z, M.mem z b → R x z → z = y) :
    ∃ f, M.Map f a b ∧ ∀ x, M.mem x a → R x (M.app f x) := by
  have dp : D1 M (fun p => ∃ x y, M.mem x a ∧ M.mem y b ∧ R x y ∧ p = M.ordered x y) := by
    intro C p hp
    apply Ctx.ex
    apply Ctx.ex
    have hx := Ctx.lift (C.head)
    have hy := C.next.head
    exact Ctx.conj (Ctx.mem hx (Ctx.const _ a)) (Ctx.conj (Ctx.mem hy (Ctx.const _ b))
      (Ctx.conj (hr _ _ _ hx hy) (Ctx.orderedEq h (Ctx.lift (Ctx.lift hp)) hx hy)))
  obtain ⟨f,hf⟩ := h.sep (box M a b) dp
  have get (x y : M.obj) (hy : M.atPair f x y) : M.mem x a ∧ M.mem y b ∧ R x y := by
    obtain ⟨_,z,w,hz,hw,hr,e⟩ := (hf _).mp hy
    obtain ⟨rfl,rfl⟩ := h.ordered_inj e
    exact ⟨hz,hw,hr⟩
  have ev (x : M.obj) (hx : M.mem x a) :
      M.mem (M.app f x) b ∧ M.atPair f x (M.app f x) ∧ R x (M.app f x) := by
    obtain ⟨y,hy,hxy,unique⟩ := hu _ hx
    have edge : M.atPair f x y :=
      (hf _).mpr ⟨h.in_box hx hy,x,y,hx,hy,hxy,rfl⟩
    rw [h.application f x y edge (fun z hz => unique z (get _ _ hz).2.1 (get _ _ hz).2.2)]
    exact ⟨hy,edge,hxy⟩
  refine ⟨f,⟨?_,fun x hx => ⟨(ev x hx).1,(ev x hx).2.1⟩⟩,fun x hx => (ev x hx).2.2⟩
  intro t ht
  obtain ⟨_,x,y,hx,hy,hr,rfl⟩ := (hf _).mp ht
  obtain ⟨w,_,_,u⟩ := hu _ hx
  have eq := (u y hy hr).trans (u _ (ev _ hx).1 (ev _ hx).2.2).symm
  exact ⟨x,hx,congrArg (M.ordered x) eq⟩

end IU621
