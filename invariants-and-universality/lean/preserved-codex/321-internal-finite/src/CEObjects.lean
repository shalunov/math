import IU823Pair
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def cut (M : Model.{u}) (a : M.obj) (p : M.obj → Prop) :=
  pick M.empty fun b => ∀ x, M.mem x b ↔ M.mem x a ∧ p x
def img (M : Model.{u}) (a : M.obj) (f : M.obj → M.obj) :=
  pick M.empty fun b => ∀ y, M.mem y b ↔ ∃ x, M.mem x a ∧ y = f x

theorem mem_cut (a : M.obj) {p : M.obj → Prop} (d : D (base M) p) (x : M.obj) :
    M.mem x (cut M a p) ↔ M.mem x a ∧ p x := by
  obtain ⟨b,hb⟩ := sep a d
  unfold cut
  rw [pick_spec hb (fun c hc => M.ext c b fun t => (hc t).trans (hb t).symm)]
  exact hb x
theorem mem_img (a : M.obj) {f : M.obj → M.obj} (d : V (base M) f) (y : M.obj) :
    M.mem y (img M a f) ↔ ∃ x, M.mem x a ∧ y = f x := by
  obtain ⟨b,hb⟩ := IU823FO.replace a d
  unfold img
  rw [pick_spec hb (fun c hc => M.ext c b fun t => (hc t).trans (hb t).symm)]
  exact hb y
theorem dsub (e : V A f) (t : V A g) : D A (fun a => M.sub (f a) (g a)) := by
  unfold Sets.sub; fd
theorem dat (e : V A f) (t : V A g) (s : V A h) :
    D A (fun a => M.atPair (f a) (g a) (h a)) := (t.ord s).mem e
theorem dpow (e : V A f) : V A (fun a => M.power (f a)) := by
  apply V.spec (r:=fun a x => ∀ z, M.mem z x ↔ M.sub z (f a))
  · unfold Sets.sub; fd
  · intro a x
    exact ⟨fun h => M.ext _ _ fun z => (h z).trans (M.power_spec _ _).symm,
      by rintro rfl; exact M.power_spec _⟩
theorem dcut {p : Γ → M.obj → Prop} (e : V A f)
    (d : D A.up (fun a => p a.1 a.2)) :
    V A (fun a => cut M (f a) (p a)) := by
  have h : D A.up.up (fun a => p a.1.1 a.2) := by
    apply D.pull (r:=fun x : (Γ × M.obj) × M.obj => (x.1.1,x.2)) d
    intro t ht
    rcases ht with rfl|⟨x,hx,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨_,.inr ⟨x,hx,rfl⟩,rfl⟩
  unfold cut; apply V.pick; · exact V.const _
  apply D.all; apply D.iff; · fd
  apply D.and; · fd
  exact h
theorem dimg {p : Γ → M.obj → M.obj} (e : V A f)
    (d : V A.up (fun a => p a.1 a.2)) :
    V A (fun a => img M (f a) (p a)) := by
  have h : V A.up.up.up (fun a => p a.1.1.1 a.2) := by
    apply V.pull (r:=fun x : ((Γ × M.obj) × M.obj) × M.obj => (x.1.1.1,x.2)) d
    intro t ht
    rcases ht with rfl|⟨x,hx,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨_,.inr ⟨_,.inr ⟨x,hx,rfl⟩,rfl⟩,rfl⟩
  unfold img; apply V.pick; · exact V.const _
  apply D.all; apply D.iff; · fd
  apply D.ex; apply D.and; · fd
  apply V.eq; · fd
  exact h

def add (M : Model.{u}) (a x : M.obj) := M.sUnion (M.pair a (M.pair x x))
def un (M : Model.{u}) (a b : M.obj) := M.sUnion (M.pair a b)
def cap (M : Model.{u}) (a b : M.obj) := cut M a (fun x => M.mem x b)
def prod (M : Model.{u}) (a b : M.obj) :=
  M.sUnion (img M a (fun x => img M b (fun y => M.ordered x y)))
theorem dadd (e : V A f) (t : V A g) : V A (fun a => add M (f a) (g a)) :=
  (e.pair (t.pair t)).su
theorem dun (e : V A f) (t : V A g) : V A (fun a => un M (f a) (g a)) := (e.pair t).su
theorem dcap (e : V A f) (t : V A g) : V A (fun a => cap M (f a) (g a)) :=
  dcut e ((V.last _).mem t.up)
theorem dprod (e : V A f) (t : V A g) : V A (fun a => prod M (f a) (g a)) := by
  unfold prod; apply V.su; apply dimg e; apply dimg t.up; fd
syntax "objstep" : tactic
macro_rules
  | `(tactic| objstep) => `(tactic| first
    | fo2 | with_reducible apply dsub
    | with_reducible apply dat | with_reducible apply dpow | with_reducible apply dadd
    | with_reducible apply dun | with_reducible apply dcap | with_reducible apply dprod
    | with_reducible apply dcut | with_reducible apply dimg | with_reducible apply V.ite)
macro "ob" : tactic => `(tactic| repeat' objstep)

theorem mem_un (a b x : M.obj) : M.mem x (un M a b) ↔ M.mem x a ∨ M.mem x b := by
  unfold un; rw [M.union_spec]; simp only [M.pair_spec]
  exact ⟨by rintro ⟨_,rfl|rfl,h⟩; exact .inl h; exact .inr h,
    fun h => h.elim (fun e => ⟨_,.inl rfl,e⟩) (fun e => ⟨_,.inr rfl,e⟩)⟩
theorem mem_add (a b x : M.obj) : M.mem x (add M a b) ↔ M.mem x a ∨ x = b := by
  change M.mem x (un M a (M.pair b b)) ↔ _
  rw [mem_un,M.pair_spec,or_self]
theorem mem_cap (a b x : M.obj) : M.mem x (cap M a b) ↔ M.mem x a ∧ M.mem x b :=
  mem_cut a (p:=fun x => M.mem x b) (by ob) x
theorem mem_prod (a b t : M.obj) : M.mem t (prod M a b) ↔
    ∃ x y, M.mem x a ∧ M.mem y b ∧ t = M.ordered x y := by
  unfold prod; rw [M.union_spec]
  have r := mem_img a (f:=fun x => img M b (fun y => M.ordered x y)) (by ob)
  have s (x : M.obj) := mem_img b (f:=fun y => M.ordered x y) (by ob)
  constructor
  · rintro ⟨u,hu,e⟩
    obtain ⟨x,hx,rfl⟩ := (r u).mp hu
    obtain ⟨y,hy,eq⟩ := (s x t).mp e
    exact ⟨x,y,hx,hy,eq⟩
  · rintro ⟨x,y,hx,hy,rfl⟩
    exact ⟨_,(r _).mpr ⟨x,hx,rfl⟩,(s x _).mpr ⟨y,hy,rfl⟩⟩
theorem at_prod (a b x y : M.obj) :
    M.atPair (prod M a b) x y ↔ M.mem x a ∧ M.mem y b := by
  constructor
  · intro h
    obtain ⟨u,v,hu,hv,e⟩ := (mem_prod _ _ _).mp h
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) e
    exact ⟨hu,hv⟩
  · rintro ⟨hx,hy⟩; exact (mem_prod _ _ _).mpr ⟨x,y,hx,hy,rfl⟩

theorem subrefl (a : M.obj) : M.sub a a := fun _ => id
theorem subtrans (e : M.sub a b) (t : M.sub b c) : M.sub a c := fun x h => t x (e x h)
theorem subeq (e : M.sub a b) (t : M.sub b a) : a = b := M.ext a b fun x => ⟨e x,t x⟩
theorem emsub (a : M.obj) : M.sub M.empty a := fun x h => (M.empty_spec x h).elim
theorem cap_eq (e : M.sub a b) : cap M a b = a :=
  M.ext _ _ fun x => (mem_cap _ _ _).trans ⟨And.left,fun h => ⟨h,e x h⟩⟩
theorem cap_symm (a b : M.obj) : cap M a b = cap M b a :=
  M.ext _ _ fun x => by rw [mem_cap,mem_cap,and_comm]

end CE321
