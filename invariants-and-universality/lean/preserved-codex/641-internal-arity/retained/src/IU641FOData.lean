import IU641FOChoice

/-! Sequences, real classes and pointwise classes in pure membership.
The model's arbitrary app field is never used. -/
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

def over (M : Model.{u}) (d s : M.obj) :=
  IsSeq (fun i : N M => read M s i.v) s ∧ ∀ i : N M, M.mem (read M s i.v) d

def space (M : Model.{u}) (d : M.obj) :=
  pick M.empty (fun b => ∀ s, M.mem s b ↔ over M d s)

theorem over_bound {d s : M.obj} (h : over M d s) :
    M.mem s (M.power (M.power (M.power (M.sUnion (M.pair M.omega d))))) := by
  apply (M.power_spec _ _).mpr
  intro z hz
  obtain ⟨i,rfl⟩ := (h.1 z).mp hz
  have hi : M.mem i.v (M.sUnion (M.pair M.omega d)) :=
    (M.union_spec _ _).mpr ⟨M.omega,(M.pair_spec _ _ _).mpr (.inl rfl),i.ok⟩
  have hr : M.mem (read M s i.v) (M.sUnion (M.pair M.omega d)) :=
    (M.union_spec _ _).mpr ⟨d,(M.pair_spec _ _ _).mpr (.inr rfl),h.2 i⟩
  apply (M.power_spec _ _).mpr
  intro w hw
  rcases (M.pair_spec _ _ _).mp hw with rfl|rfl <;>
    apply (M.power_spec _ _).mpr <;> intro y hy <;>
    rcases (M.pair_spec _ _ _).mp hy with rfl|rfl <;> assumption

theorem pick_set (M : Model.{u}) {p : M.obj → Prop} (h : ∃ b, ∀ x, M.mem x b ↔ p x) :
    ∀ x, M.mem x (pick M.empty (fun b => ∀ y, M.mem y b ↔ p y)) ↔ p x := by
  obtain ⟨b,hb⟩ := h
  rw [pick_spec (p:=fun b => ∀ y, M.mem y b ↔ p y) hb
    (fun a ha => M.ext a b fun y => (ha y).trans (hb y).symm)]
  exact hb

theorem space_spec (M : Model.{u}) (d s : M.obj) : M.mem s (space M d) ↔ over M d s := by
  apply pick_set
  have hd : D (base M) (over M d) := by
    unfold over IsSeq
    fo
  obtain ⟨w,h⟩ := sep (M.power (M.power (M.power (M.sUnion (M.pair M.omega d))))) hd
  exact ⟨w,fun x => (h x).trans ⟨And.right,fun hx => ⟨over_bound hx,hx⟩⟩⟩

def cantor (M : Model.{u}) := M.power M.omega
def grid (M : Model.{u}) := space M (cantor M)

theorem real_mem (r : Real M) : M.mem r.v (cantor M) := (M.power_spec _ _).mpr r.sub

def E0 (M : Model.{u}) (x y : M.obj) :=
  ∃ k : N M, ∀ n : N M, k ≤ n → (M.mem n.v x ↔ M.mem n.v y)

theorem E0_refl (M : Model.{u}) (x : M.obj) : E0 M x x := ⟨0,fun _ _ => Iff.rfl⟩

theorem E0_symm {x y : M.obj} (h : E0 M x y) : E0 M y x := by
  obtain ⟨k,e⟩ := h
  exact ⟨k,fun n hn => (e n hn).symm⟩

theorem E0_trans {x y z : M.obj} (h : E0 M x y) (g : E0 M y z) : E0 M x z := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  rcases total i j with l|l
  · exact ⟨j,fun n hn => (hi n (ll l hn)).trans (hj n hn)⟩
  · exact ⟨i,fun n hn => (hi n hn).trans (hj n (ll (le_of_lt l) hn))⟩

def E3 (M : Model.{u}) (x y : M.obj) :=
  ∀ i : N M, E0 M (read M x i.v) (read M y i.v)

def cls (M : Model.{u}) (x : M.obj) :=
  pick M.empty (fun q => ∀ y, M.mem y q ↔ M.mem y (cantor M) ∧ E0 M x y)

def cls3 (M : Model.{u}) (x : M.obj) :=
  pick M.empty (fun q => ∀ y, M.mem y q ↔ M.mem y (grid M) ∧ E3 M x y)

theorem clsV {x : Γ → M.obj} (hx : V A x) : V A (fun a => cls M (x a)) := by
  unfold cls E0
  apply V.pick (V.const _)
  fo

theorem cls3V {x : Γ → M.obj} (hx : V A x) : V A (fun a => cls3 M (x a)) := by
  unfold cls3 E3 E0
  apply V.pick (V.const _)
  fo

theorem cls_spec (M : Model.{u}) (x y : M.obj) :
    M.mem y (cls M x) ↔ M.mem y (cantor M) ∧ E0 M x y := by
  apply pick_set
  exact sep (cantor M) (p:=E0 M x) (by unfold E0; fo)

theorem cls3_spec (M : Model.{u}) (x y : M.obj) :
    M.mem y (cls3 M x) ↔ M.mem y (grid M) ∧ E3 M x y := by
  apply pick_set
  exact sep (grid M) (p:=E3 M x) (by unfold E3 E0; fo)

theorem cls_eq {x y : M.obj} (hy : M.mem y (cantor M)) :
    cls M x = cls M y ↔ E0 M x y := by
  constructor
  · intro e
    have h := (cls_spec M y y).mpr ⟨hy,E0_refl M y⟩
    rw [← e] at h
    exact ((cls_spec M x y).mp h).2
  · intro e
    apply M.ext
    intro z
    rw [cls_spec,cls_spec]
    exact and_congr_right fun _ => ⟨E0_trans (E0_symm e),E0_trans e⟩

theorem cls3_eq {x y : M.obj} (hy : M.mem y (grid M)) :
    cls3 M x = cls3 M y ↔ E3 M x y := by
  constructor
  · intro e
    have h := (cls3_spec M y y).mpr ⟨hy,fun _ => E0_refl M _⟩
    rw [← e] at h
    exact ((cls3_spec M x y).mp h).2
  · intro e
    apply M.ext
    intro z
    rw [cls3_spec,cls3_spec]
    exact and_congr_right fun _ =>
      ⟨fun h i => E0_trans (E0_symm (e i)) (h i),fun h i => E0_trans (e i) (h i)⟩

def Q (M : Model.{u}) := pick M.empty (fun q =>
  ∀ y, M.mem y q ↔ ∃ x, M.mem x (cantor M) ∧ y = cls M x)
def X3 (M : Model.{u}) := pick M.empty (fun q =>
  ∀ y, M.mem y q ↔ ∃ x, M.mem x (grid M) ∧ y = cls3 M x)

theorem Q_spec (M : Model.{u}) (y : M.obj) :
    M.mem y (Q M) ↔ ∃ x, M.mem x (cantor M) ∧ y = cls M x :=
  pick_set M (replace _ (clsV (V.root M))) y

theorem X3_spec (M : Model.{u}) (y : M.obj) :
    M.mem y (X3 M) ↔ ∃ x, M.mem x (grid M) ∧ y = cls3 M x :=
  pick_set M (replace _ (cls3V (V.root M))) y

end IU641.FO
