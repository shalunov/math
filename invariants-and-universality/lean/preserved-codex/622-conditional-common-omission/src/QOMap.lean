import Recipient621
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open IU16410 IU621
namespace IU622Bind
universe u
variable {M : Sets.{u}} {A B C U V a b x y : M.obj}

/-- Each direction is a graph of the one membership structure. -/
structure Iso (M : Sets.{u}) (A B : M.obj) where
  f : M.obj
  g : M.obj
  map : M.Map f A B
  back : M.Map g B A
  left : ∀ x, M.mem x A → M.app g (M.app f x) = x
  right : ∀ y, M.mem y B → M.app f (M.app g y) = y

namespace Iso
variable (e : Iso M A B)

def inv : Iso M B A := ⟨e.g,e.f,e.back,e.map,e.right,e.left⟩

theorem inj : M.InjOn e.f A :=
  fun x y hx hy k => (e.left x hx).symm.trans ((congrArg (M.app e.g) k).trans (e.left y hy))

theorem onto : M.Onto e.f A B := fun _ hy => ⟨_,(e.back.2 _ hy).1,e.right _ hy⟩

include e in
theorem le : M.AtMost A B := ⟨e.f,e.map,e.inj⟩

include e in
theorem change_bound (h : ZF M) (d : Iso M U V) : M.AtMost A U ↔ M.AtMost B V :=
  ⟨fun w => h.trans e.inv.le (h.trans w d.le),fun w => h.trans e.le (h.trans w d.inv.le)⟩

theorem of_bij (h : ZF M) {f : M.obj} (mf : M.Map f A B) (fi : M.InjOn f A)
    (fo : M.Onto f A B) : ∃ e : Iso M A B, e.f = f := by
  obtain ⟨g,mg,v⟩ := h.graph B A (R := fun y x => M.atPair f x y)
    (fun X _ _ u w => Ctx.edge h (X.const _) w u) (by
      intro y hy
      obtain ⟨t,ht,eq⟩ := fo _ hy
      exact ⟨_,ht,(h.edge_iff mf _ _).mpr ⟨ht,eq⟩,
        fun _ hz r => fi _ _ hz ht ((h.map_eval mf r).2.trans eq.symm)⟩)
  have r (y) (hy : M.mem y B) := (h.map_eval mf (v _ hy)).2
  exact ⟨⟨f,g,mf,mg,fun x hx => fi _ _ (mg.2 _ (mf.2 _ hx).1).1 hx
    (r _ (mf.2 _ hx).1),r⟩,rfl⟩

def Image (a b : M.obj) : Prop :=
  ∀ y, M.mem y b ↔ ∃ x, M.mem x a ∧ M.app e.f x = y

theorem image_mem (u : e.Image a b) (sa : M.sub a A) (hx : M.mem x A) :
    M.mem (M.app e.f x) b ↔ M.mem x a := by
  rw [u]
  refine ⟨?_,fun v => ⟨x,v,rfl⟩⟩
  rintro ⟨z,hz,t⟩
  exact e.inj _ _ (sa _ hz) hx t ▸ hz

theorem image_sub (u : e.Image a b) (sa : M.sub a A) : M.sub b B := by
  intro y hy
  obtain ⟨w,hw,rfl⟩ := (u _).mp hy
  exact (e.map.2 _ (sa _ hw)).1

theorem image_inv (u : e.Image a b) (sa : M.sub a A) : e.inv.Image b a := by
  intro x
  constructor
  · exact fun hx => ⟨_,(u _).mpr ⟨x,hx,rfl⟩,e.left _ (sa _ hx)⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨w,hw,rfl⟩ := (u _).mp hy
    change M.mem (M.app e.g (M.app e.f w)) a
    rw [e.left _ (sa _ hw)]
    exact hw

theorem image_of_iff (sa : M.sub a A) (sb : M.sub b B)
    (eq : ∀ x, M.mem x A → (M.mem x a ↔ M.mem (M.app e.f x) b)) : e.Image a b := by
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := e.onto _ (sb _ hy)
    exact ⟨x,(eq _ hx).mpr hy,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact (eq _ (sa _ hx)).mp hx

theorem image_graph (h : ZF M) :
    ∃ F, M.Map F (M.power A) (M.power B) ∧
      ∀ a, M.sub a A → e.Image a (M.app F a) := by
  let hit := fun a y => ∃ x, M.mem x a ∧ M.atPair e.f x y
  have dh : D2 M hit := by
    intro X _ _ u v
    unfold hit
    apply Ctx.ex
    exact Ctx.conj (Ctx.mem X.head (Ctx.lift u))
      (Ctx.edge h (Ctx.const _ _) X.head (Ctx.lift v))
  have d : D2 M (fun a b => ∀ y, M.mem y b ↔ hit a y) := by
    intro X _ _ u v
    apply Ctx.all
    exact Ctx.iff (Ctx.mem X.head (Ctx.lift v)) (dh _ _ _ (Ctx.lift u) X.head)
  obtain ⟨F,mF,ev⟩ := h.graph (M.power A) (M.power B) d (by
    intro a _
    obtain ⟨b,s⟩ := h.sep B (P := hit a) (fun X _ u => dh _ _ _ (X.const _) u)
    have eq (y) : M.mem y b ↔ hit a y := by
      rw [s]
      refine ⟨And.right,fun w => ⟨?_,w⟩⟩
      obtain ⟨x,_,r⟩ := w
      obtain ⟨hx,rfl⟩ := h.map_eval e.map r
      exact (e.map.2 _ hx).1
    exact ⟨b,(h.power _ _).mpr (fun _ t => ((s _).mp t).1),eq,
      fun _ _ v => h.ext _ _ (fun y => (v y).trans (eq y).symm)⟩)
  refine ⟨F,mF,fun a sa y => ?_⟩
  rw [ev _ ((h.power _ _).mpr sa)]
  exact ⟨fun ⟨x,hx,t⟩ => ⟨x,hx,(h.map_eval e.map t).2⟩,
    fun ⟨x,hx,t⟩ => ⟨x,hx,(h.edge_iff e.map _ _).mpr ⟨sa _ hx,t⟩⟩⟩

theorem powers (h : ZF M) :
    ∃ w : Iso M (M.power A) (M.power B), ∀ a, M.sub a A → e.Image a (M.app w.f a) := by
  obtain ⟨f,mf,u⟩ := e.image_graph h
  obtain ⟨g,mg,v⟩ := e.inv.image_graph h
  have left (a) (ha : M.mem a (M.power A)) : M.app g (M.app f a) = a := by
    have s := (h.power _ _).mp ha
    have b := u _ s
    have r := v _ (e.image_sub b s)
    exact h.ext _ _ (fun x => (r x).trans (e.image_inv b s x).symm)
  have right (b) (hb : M.mem b (M.power B)) : M.app f (M.app g b) = b := by
    have s := (h.power _ _).mp hb
    have a := v _ s
    have r := u _ (e.inv.image_sub a s)
    exact h.ext _ _ (fun x => (r x).trans (e.inv.image_inv a s x).symm)
  exact ⟨⟨f,g,mf,mg,left,right⟩,u⟩

theorem cut (h : ZF M) (sa : M.sub a A) (u : e.Image a b) :
    ∃ d : Iso M a b, ∀ x, M.mem x a → M.app d.f x = M.app e.f x := by
  obtain ⟨f,mf,v⟩ := h.graph a b (R := M.atPair e.f)
    (fun X _ _ r s => Ctx.edge h (X.const _) r s) (by
      intro x hx
      exact ⟨_,(u _).mpr ⟨x,hx,rfl⟩,(e.map.2 _ (sa _ hx)).2,
        fun _ _ z => (h.map_eval e.map z).2.symm⟩)
  have val (x) (hx : M.mem x a) := (h.map_eval e.map (v _ hx)).2.symm
  have fi : M.InjOn f a := fun _ _ r s t => e.inj _ _ (sa _ r) (sa _ s)
    ((val _ r).symm.trans (t.trans (val _ s)))
  have fo : M.Onto f a b := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (u _).mp hy
    exact ⟨x,hx,val _ hx⟩
  obtain ⟨d,rfl⟩ := of_bij h mf fi fo
  exact ⟨d,val⟩
end Iso
end IU622Bind
