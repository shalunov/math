import IU622Logic
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
open IU16410
universe u
namespace IU622
variable {M : Sets.{u}} {A : Type u}

/-- The membership language does not contain a total application symbol.
Use graphs on their actual domains to interpret internal maps. -/
def Graph (M : Sets) (f a b : M.obj) : Prop :=
  (∀ p, M.mem p f → ∃ x y, M.mem x a ∧ p = M.ordered x y) ∧
    ∀ x, M.mem x a → ∃ y, M.mem y b ∧ M.atPair f x y ∧ ∀ z, M.atPair f x z → z = y

theorem ord_inj (Z : ZF M) {x y a b : M.obj} (h : M.ordered x y = M.ordered a b) :
    x = a ∧ y = b := by
  have s : M.mem (M.singleton x) (M.ordered a b) := by
    rw [← h]
    exact (Z.pair _ _ _).mpr (.inl rfl)
  have f : x = a := by
    have : M.mem a (M.singleton x) := by
      rcases (Z.pair _ _ _).mp s with e|e
      · rw [e]; exact (Z.pair _ _ _).mpr (.inl rfl)
      · rw [e]; exact (Z.pair _ _ _).mpr (.inl rfl)
    exact ((Z.pair _ _ _).mp this).elim Eq.symm Eq.symm
  subst a
  refine ⟨rfl,?_⟩
  have aux : ∀ u v, M.ordered x u = M.ordered x v → u = x ∨ u = v := by
    intro u v e
    have t : M.mem (M.pair x u) (M.ordered x v) := by
      rw [← e]; exact (Z.pair _ _ _).mpr (.inr rfl)
    have hu := (Z.pair x u u).mpr (.inr rfl)
    rcases (Z.pair _ _ _).mp t with p|p
    · rw [p] at hu
      exact .inl (((Z.pair _ _ _).mp hu).elim id id)
    · rw [p] at hu
      exact (Z.pair _ _ _).mp hu
  exact (aux y b h).elim (fun hy => (aux b y h.symm).elim
    (fun hb => hy.trans hb.symm) Eq.symm) id

theorem value (Z : ZF M) {f a b x y : M.obj} (hf : M.Map f a b) (e : M.atPair f x y) :
    M.mem x a ∧ y = M.app f x := by
  obtain ⟨w,hw,he⟩ := hf.1 _ e
  obtain ⟨rfl,rfl⟩ := ord_inj Z he
  exact ⟨hw,rfl⟩

theorem graph_iff (Z : ZF M) (f a b : M.obj) : Graph M f a b ↔ M.Map f a b := by
  constructor
  · rintro ⟨h,g⟩
    constructor
    · intro p hp
      obtain ⟨x,y,hx,rfl⟩ := h p hp
      obtain ⟨z,_,hz,hz'⟩ := g x hx
      exact ⟨x,hx,by rw [Z.application _ _ _ hz hz',hz' y hp]⟩
    · intro x hx
      obtain ⟨y,hy,hxy,e⟩ := g x hx
      rw [Z.application _ _ _ hxy e]
      exact ⟨hy,hxy⟩
  · intro hf
    constructor
    · intro p hp
      obtain ⟨x,hx,rfl⟩ := hf.1 p hp
      exact ⟨_,_,hx,rfl⟩
    · exact fun x hx => ⟨_,(hf.2 x hx).1,(hf.2 x hx).2,fun _ h => (value Z hf h).2⟩

variable {e : Env M A} {f a b : A → M.obj}
theorem V.map (Z : ZF M) (hf : V e f) (ha : V e a) (hb : V e b) :
    D e (fun t => M.Map (f t) (a t) (b t)) := by
  have g : D e (fun t => Graph M (f t) (a t) (b t)) := by
    unfold Graph
    apply D.and
    · apply D.all
      apply D.imp ((last e).mem hf.up)
      apply D.ex
      apply D.ex
      exact ((last e.up).up.mem ha.up.up.up).and
        (V.ordered Z (last e.up).up (last e.up.up) (last e).up.up)
    · apply D.all
      apply D.imp ((last e).mem ha.up)
      apply D.ex
      apply D.and ((last e.up).mem hb.up.up)
      apply D.and (V.atPair Z hf.up.up (last e).up (last e.up))
      apply D.all
      exact (V.atPair Z hf.up.up.up (last e).up.up (last e.up.up)).imp
        ((last e.up.up).eq (last e.up).up)
  exact g.congr fun _ => graph_iff Z _ _ _

theorem V.onto (Z : ZF M) (hf : V e f) (ha : V e a) (hb : V e b) :
    D e (fun t => M.Map (f t) (a t) (b t) ∧ M.Onto (f t) (a t) (b t)) := by
  have g : D e (fun t => M.Map (f t) (a t) (b t) ∧
      ∀ y, M.mem y (b t) → ∃ x, M.mem x (a t) ∧ M.atPair (f t) x y) := by
    apply D.and (V.map Z hf ha hb)
    apply D.all
    apply D.imp ((last e).mem hb.up)
    apply D.ex
    exact ((last e.up).mem ha.up.up).and (V.atPair Z hf.up.up (last e.up) (last e).up)
  apply g.congr
  intro t
  refine and_congr_right fun H => forall_congr' fun y => imp_congr_right fun _ => ?_
  refine exists_congr fun x => and_congr_right fun hx => ?_
  exact ⟨fun p => (value Z H p).2.symm,fun p => p ▸ (H.2 _ hx).2⟩

theorem V.sub (ha : V e a) (hb : V e b) : D e (fun t => M.sub (a t) (b t)) := by
  unfold Sets.sub
  apply D.all
  exact ((last e).mem ha.up).imp ((last e).mem hb.up)

theorem V.transitive (ha : V e a) : D e (fun t => M.isTrans (a t)) := by
  unfold Sets.isTrans
  apply D.all
  exact ((last e).mem ha.up).imp ((last e).sub ha.up)

/-- The paper's T(a) contains a, including when a itself is a real. -/
def TC (M : Sets) (a t : M.obj) : Prop :=
  M.isTrans t ∧ M.mem a t ∧ ∀ b, M.isTrans b → M.mem a b → M.sub t b

theorem V.tc (ha : V e a) (hb : V e b) : D e (fun t => TC M (a t) (b t)) := by
  unfold TC
  apply D.and hb.transitive
  apply D.and (ha.mem hb)
  apply D.all
  exact (last e).transitive.imp ((ha.up.mem (last e)).imp (hb.up.sub (last e)))

theorem tc_unique (Z : ZF M) {x a b : M.obj} (h : TC M x a) (k : TC M x b) : a = b :=
  Z.ext _ _ fun t => ⟨h.2.2 _ k.1 k.2.1 t,k.2.2 _ h.1 h.2.1 t⟩

/-- An internal bound for products, independent of any choice operation. -/
def box (M : Sets) (a b : M.obj) : M.obj := M.power (M.power (M.sUnion (M.pair a b)))

theorem box_mem (Z : ZF M) {x y a b : M.obj} (hx : M.mem x a) (hy : M.mem y b) :
    M.mem (M.ordered x y) (box M a b) := by
  have X := (Z.union (M.pair a b) x).mpr ⟨a,(Z.pair _ _ _).mpr (.inl rfl),hx⟩
  have Y := (Z.union (M.pair a b) y).mpr ⟨b,(Z.pair _ _ _).mpr (.inr rfl),hy⟩
  apply (Z.power _ _).mpr
  intro z hz
  apply (Z.power _ _).mpr
  intro w hw
  rcases (Z.pair _ _ _).mp hz with rfl|rfl
  · rcases (Z.pair _ _ _).mp hw with rfl|rfl <;> exact X
  · rcases (Z.pair _ _ _).mp hw with rfl|rfl
    · exact X
    · exact Y

theorem map_bound (Z : ZF M) {f a b c : M.obj} (h : M.Map f a b) (k : M.sub a c) :
    M.mem f (M.power (box M c b)) := by
  apply (Z.power _ _).mpr
  intro p hp
  obtain ⟨x,hx,rfl⟩ := h.1 p hp
  exact box_mem Z (k x hx) (h.2 x hx).1

end IU622
