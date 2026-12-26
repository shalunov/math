import IU641Fixed
import IU641Cut

/-! A dense open word test can be forced after *any* binary prefix
of the prescribed internal length, with one common block of bits. -/
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open InvariantsUniversality.Chapter6
namespace Bands
variable {k n b i j l w z : N M}

def Covers (r : M.obj) (n l a w : N M) :=
  l ≤ lo w ∧ ∀ u, u < a → ∃ t, M.mem (cp n t).v r ∧ lo t ≤ lo w ∧
    ∀ i, i < lo t → look t i = if i < l then look u i else look w i

theorem coversD {r : Γ → M.obj} {n l a w : Γ → N M} (hr : V A r)
    (hn : Num A n) (hl : Num A l) (ha : Num A a) (hw : Num A w) :
    D A (fun x => Covers (r x) (n x) (l x) (a x) (w x)) := by
  unfold Covers
  repeat' first | with_reducible apply Num.look | fo2

theorem cover_all {r : M.obj} (d : DenseCode M r) (n l a : N M) :
    ∃ w, Covers r n l a w := by
  apply D.ind (r:=fun a => ∃ w, Covers r n l a w) _ _ _ a
  · repeat' first | with_reducible apply coversD | fo2
  · exact ⟨cp l 0, by rw [lo_cp]; exact refl _, fun u h => (lt0 u h).elim⟩
  intro u ih
  obtain ⟨w,hl,h⟩ := ih
  let f (i : N M) := if i < l then look u i else look w i
  have hf : Inside f := graph_exists (by unfold f; fw)
  obtain ⟨t,⟨b,e⟩,ht⟩ := d n (tab (lo w) f)
  rw [lo_tab] at b e
  have old (i : N M) (hi : i < lo w) : f i = look t i :=
    (look_tab hf hi).symm.trans (e i hi)
  refine ⟨t,ll hl b,?_⟩
  intro v hv
  rcases ltS.mp hv with rfl|g
  · refine ⟨t,ht,refl _,?_⟩
    intro i _
    split
    next p => simpa only [f,ite_eq_left p] using (old i (tll p hl)).symm
    next => rfl
  obtain ⟨q,hq,hb,c⟩ := h v g
  refine ⟨q,hq,ll hb b,?_⟩
  intro i hi
  rw [c i hi,← old i (tll hi hb)]
  unfold f
  split <;> rfl

def band (r : M.obj) (n l : N M) :=
  pick 0 (IsFirst (Covers r n l (S (InternalJ.bound l))))

theorem bandN {r : Γ → M.obj} {n l : Γ → N M}
    (hr : V A r) (hn : Num A n) (hl : Num A l) :
    Num A (fun x => band (r x) (n x) (l x)) := by
  unfold band
  apply Num.pick
  unfold IsFirst
  repeat' first | with_reducible apply coversD | with_reducible apply InternalJ.num_bound | fo2

theorem band_spec {r : M.obj} (d : DenseCode M r) (n l : N M) :
    Covers r n l (S (InternalJ.bound l)) (band r n l) := by
  obtain ⟨w,h⟩ := first_exists (p:=Covers r n l (S (InternalJ.bound l)))
    (by repeat' first | with_reducible apply coversD | fo2) (cover_all d _ _ _)
  unfold band
  rw [pick_spec h (fun _ g => first_unique g h)]
  exact h.1

theorem band_hits {r x : M.obj} (d : DenseCode M r)
    (hx : M.mem x (cantor M)) (n l : N M)
    (a : ∀ i, l ≤ i → i < lo (band r n l) → (M.mem i.v x ↔ look (band r n l) i ≠ 0)) :
    ∃ t, M.mem (cp n t).v r ∧ ∀ i, i < lo t → (M.mem i.v x ↔ look t i ≠ 0) := by
  let y : Real M := ⟨x,(M.power_spec _ _).mp hx⟩
  obtain ⟨t,h,u,e⟩ := (band_spec d n l).2 _ (ltS.mpr (InternalJ.bound_tab y l))
  refine ⟨t,h,?_⟩
  intro i hi
  rw [e i hi]
  rcases split_lt i l with g|g
  · rw [ite_eq_left g,look_tab (bitIn y) g]
    change M.mem i.v x ↔ (if M.mem i.v x then (1 : N M) else 0) ≠ 0
    split
    next b => exact iff_of_true b nz
    next b => exact iff_of_false b (fun v => v rfl)
  · rw [ite_eq_right (nlt g)]
    exact a i g (tll hi u)

end Bands
end IU641.FO
