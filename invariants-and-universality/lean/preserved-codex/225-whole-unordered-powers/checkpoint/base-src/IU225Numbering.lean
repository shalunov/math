import IU225Symmetry
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Necessity
open IU225.Avoid IU225.Shuffle IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {A B : ListCode M} {a b c d E F H Z : M.obj} {q x y z i j : N M}

variable {s t : M.obj} {w : N M}
def firstIn (s : M.obj) := pick (0 : N M) (fun i => Has s i ∧ ∀ j, Has s j → i ≤ j)
def labels (H : M.obj) (q : N M) :=
  collect M fun x => ∃ s, Active M H q s ∧ firstIn s = x
def slot (B : ListCode M) (H : M.obj) (q : N M) (s : M.obj) :=
  cp q (rank (labels H q) (B.len q) (firstIn s))

variable {Γ : Type u} {C : Ctx M Γ}
theorem firstN {r : Γ → M.obj} (u : V C r) :
    Num C (fun z => firstIn (r z)) := by
  unfold firstIn; apply Num.pick; unfold Has; fd
theorem labelsV (H : M.obj) {k : Γ → N M} (u : Num C k) :
    V C (fun z => labels H (k z)) := by
  unfold labels collect; apply V.pick (V.const _); unfold Active
  repeat' first | with_reducible apply firstN | fo4
theorem slotN (B : ListCode M) (H : M.obj) {k : Γ → N M} {t : Γ → M.obj}
    (u : Num C k) (v : V C t) : Num C (fun z => slot B H (k z) (t z)) :=
  u.cp (rank_def (labelsV H u) (by unfold ListCode.len; fd) (firstN v))
theorem labels_iff :
    Has (labels H q) x ↔ ∃ s, Active M H q s ∧ firstIn s = x :=
  collect_spec (P:=fun i => ∃ s, Active M H q s ∧ firstIn s = i)
    (by unfold Active; repeat' first | with_reducible apply firstN | fo4) _
theorem label_mem (hs : Active M H q s) : Has (labels H q) (firstIn s) :=
  labels_iff.mpr ⟨_,hs,rfl⟩

namespace Data
variable (h : Data A B F H)
include h
theorem first_mem (hs : Active M H q s) : Has s (firstIn s) := by
  obtain ⟨x,hx⟩ := h.nonempty hs
  obtain ⟨i,hi,le⟩ := minimum hx
  have e : firstIn s = i := pick_spec (p:=fun i => Has s i ∧ ∀ j, Has s j → i ≤ j)
    ⟨hi,le⟩ (fun _ v => anti (v.2 _ hi) (le _ v.1))
  rwa [e]

theorem count (pair : TwoReals M) (hq : Has B.dom q) :
    Count (labels H q) (B.len q) := by
  obtain ⟨a,b,k,u⟩ := h.rowSample pair hq
  let R := fun i => roots A a (get b (cp q i))
  have inside (i) (hi : i < B.len q) : InRow B q (cp q i) :=
    ⟨(B.pos_pair _ _).mpr ⟨hq,hi⟩,lo_cp _ _⟩
  have p (i) (hi : i < B.len q) : Active M H q (R i) :=
    (k _).mpr ⟨_,inside _ hi,rfl⟩
  obtain ⟨l,e⟩ := code (M:=M) (f:=fun i => firstIn (R i)) (by
    unfold R; apply firstN; apply rootsV <;> wfo)
  refine ⟨l,?_⟩; unfold Lists; rw [e]
  refine ⟨fun i hi => label_mem (p _ hi),?_,?_⟩
  · intro i j hi hj w
    have x := h.first_mem (p i hi)
    have y := h.first_mem (p j hj)
    change firstIn (R i) = firstIn (R j) at w; rw [w] at x
    exact (cp_inj (u _ _ (inside i hi) (inside j hj) _ x y)).2
  · intro x hx
    obtain ⟨s,hs,rfl⟩ := labels_iff.mp hx
    obtain ⟨y,hy,rfl⟩ := (k _).mp hs
    obtain ⟨lt,v⟩ := rowIndex hy
    exact ⟨_,lt,by simp only [R,v]⟩

theorem position (pair : TwoReals M) (hs : Active M H q s) :
    B.Pos (slot B H q s) :=
  (B.pos_pair q _).mpr ⟨h.heads.range _ _ hs,rank_lt
    (h.count pair (h.heads.range _ _ hs)) (label_mem hs)⟩

theorem named (pair : TwoReals M) (hy : B.Pos y) :
    ∃ s, Active M H (lo y) s ∧ slot B H (lo y) s = y := by
  obtain ⟨i,hi,e⟩ := rank_onto (h.count pair hy.2.1) hy.2.2
  obtain ⟨s,hs,rfl⟩ := labels_iff.mp hi
  exact ⟨s,hs,by rw [slot,e,hy.1]⟩

theorem slot_unique (pair : TwoReals M) (hs : Active M H q s) (ht : Active M H w t)
    (e : slot B H q s = slot B H w t) : q = w ∧ s = t := by
  obtain ⟨rfl,k⟩ := cp_inj e
  have f := rank_inj (h.count pair (h.heads.range _ _ hs)) (label_mem hs) (label_mem ht) k
  exact h.unique pair hs ht (h.first_mem hs) (by rw [f]; exact h.first_mem ht)
end Data

end IU225.Necessity
