import IU823Join
import IU632J

/-! Internal Cantor space, its quotient, and graphs in the membership language. -/
open IU16410 IU823FO
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 600000

theorem op_iff (M : Model.{u}) (x y p : M.obj) : op M.mem x y p ↔ p = M.ordered x y := by
  have pair (a b t : M.obj) : (∀ z, M.mem z t ↔ z = a ∨ z = b) ↔ t = M.pair a b :=
    ⟨fun h => M.ext _ _ fun z => (h z).trans (M.pair_spec a b z).symm,
      by rintro rfl; exact M.pair_spec _ _⟩
  have sing (t : M.obj) : (∀ z, M.mem z t ↔ z = x) ↔ t = M.pair x x := by
    simpa only [or_self] using pair x x t
  unfold op Sets.ordered Sets.singleton
  simp only [sing, pair]

theorem app_iff (M : Model.{u}) (f a b : M.obj) :
    app M.mem f a b ↔ M.mem (M.ordered a b) f := by simp [app, op_iff]

theorem graph_exists_on (s : M.obj) {B : M.obj → Prop} {f : M.obj → M.obj}
    (d : V (base M) f) (h : ∀ a, M.mem a s → B (f a)) :
    ∃ g, graph M.mem g (fun a => M.mem a s) B ∧ ∀ a, M.mem a s → app M.mem g a (f a) := by
  obtain ⟨g, hg⟩ := IU823FO.replace s ((V.root M).ord d)
  have ap (a) (ha : M.mem a s) : app M.mem g a (f a) :=
    (app_iff M _ _ _).mpr ((hg _).mpr ⟨a, ha, rfl⟩)
  refine ⟨g, ⟨?_, fun a ha => ⟨f a, ⟨h a ha, ap a ha⟩, ?_⟩⟩, ap⟩
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := (hg _).mp hp
    exact ⟨a, f a, ha, h a ha, (op_iff M _ _ _).mpr rfl⟩
  · rintro y ⟨_, hy⟩
    obtain ⟨b, _, e⟩ := (hg _).mp ((app_iff M _ _ _).mp hy)
    obtain ⟨rfl, ey⟩ := op_inj (M:=M) e
    exact ey

def Onto (s : M.obj) (B : M.obj → Prop) :=
  ∃ f, graph M.mem f (fun a => M.mem a s) B ∧ ∀ b, B b → ∃ a, M.mem a s ∧ app M.mem f a b

def cantor (M : Model.{u}) := M.power M.omega

def tailEq (x y : M.obj) := ∃ n, M.mem n M.omega ∧
  ∀ i, M.mem i M.omega → ¬ M.mem i n → (M.mem i x ↔ M.mem i y)

def cls (x : Real M) := pick M.empty fun a =>
  ∀ y, M.mem y a ↔ M.mem y (cantor M) ∧ tailEq (M:=M) x.v y

theorem mem_cls (x : Real M) (y : M.obj) :
    M.mem y (cls x) ↔ M.mem y (cantor M) ∧ ∃ n, M.mem n M.omega ∧
      ∀ i, M.mem i M.omega → ¬ M.mem i n → (M.mem i x.v ↔ M.mem i y) := by
  obtain ⟨s, hs⟩ := sep (M:=M) (cantor M) (p:=tailEq (M:=M) x.v) (by unfold tailEq; fo)
  have eh : cls x = s := by
    apply pick_spec hs
    exact fun z hz => M.ext _ _ fun i => (hz i).trans (hs i).symm
  rw [eh]
  exact hs y

theorem v_cls {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} (h : RV A x) :
    V A (fun a => cls (x a)) := by
  apply V.pick (r:=fun a z => ∀ y, M.mem y z ↔ M.mem y (cantor M) ∧
    tailEq (M:=M) (x a).v y) (V.const _)
  unfold tailEq
  fo
  exact h.v.up.up.up.up

def quot (M : Model.{u}) := pick M.empty fun q =>
  ∀ a, M.mem a q ↔ ∃ x : Real M, a = cls x

theorem mem_quot (M : Model.{u}) (a : M.obj) :
    M.mem a (quot M) ↔ ∃ x : Real M, a = cls x := by
  obtain ⟨q, h⟩ := IU823FO.replace (cantor M) (v_cls (RV.view (V.root M)))
  have hq (z) : M.mem z q ↔ ∃ x : Real M, z = cls x := by
    rw [h]
    constructor
    · rintro ⟨b, _, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.v, (M.power_spec _ _).mpr x.sub, by rw [view_eq]⟩
  have eq : quot M = q := by
    apply pick_spec hq
    exact fun z hz => M.ext _ _ fun i => (hz i).trans (hq i).symm
  rw [eq]
  exact hq a

end InvariantsUniversality.Chapter6.InternalJ
