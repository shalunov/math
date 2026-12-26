import IU823WordsFO
import IU823Codes
open IU16410 IU823FO IU823FO.Machine Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

def Bin (w : N M) := ∀ i, i < lo w → look w i = 0 ∨ look w i = 1
def Tail (k w u : N M) := lo w ≤ lo u ∧ ∀ i, k ≤ i → i < lo w → look w i = look u i
def Hit (G : M.obj) (n w : N M) := M.mem (cp n w).v G
def DenseCode (M : Model.{u}) (G : M.obj) :=
  M.sub G M.omega ∧ ∀ (n w : N M), Bin w →
    ∃ u, Bin u ∧ Pre w u ∧ ∀ v, Bin v → Pre u v → Hit G n v
def Good (G : M.obj) (n k u : N M) := Bin u ∧ ∀ v, Bin v → Tail k u v → Hit G n v

theorem over {k w u v : N M} (h : Tail k w u) (g : Tail k u v) : Tail k w v :=
  ⟨ll h.1 g.1, fun i hi e => (h.2 i hi e).trans (g.2 i hi (tll e h.1))⟩

theorem fixBit {w k b : N M} (h : Bin w) (p : k < lo w) (hb : b = 0 ∨ b = 1) :
    ∃ v, Bin v ∧ Tail (S k) w v ∧ look v k = b := by
  let f := fun i => if i = k then b else look w i
  have hf : Inside f := graph_exists (by unfold f; fw)
  refine ⟨tab (lo w) f, ?_, ?_, look_tab hf p |>.trans (ite_eq_left rfl)⟩
  · intro i hi
    rw [lo_tab] at hi
    rw [look_tab hf hi]
    unfold f
    split
    · exact hb
    · exact h i hi
  · refine ⟨by rw [lo_tab]; exact refl _, ?_⟩
    intro i hi e
    rw [look_tab hf e]
    exact (ite_eq_right (Ne.symm (ne_of_lt (Sle.mp hi)))).symm

theorem uniform {G : M.obj} (hd : DenseCode M G) (n k : N M) :
    ∀ w, Bin w → k ≤ lo w → ∃ u, Tail k w u ∧ Good G n k u := by
  apply D.ind (r:=fun j => ∀ w, Bin w → j ≤ lo w → ∃ u, Tail j w u ∧ Good G n j u) _ _ _ k
  · unfold Good Bin Tail Hit
    fw
  · intro w hw _
    obtain ⟨u,hu,hp,h⟩ := hd.2 n w hw
    exact ⟨u,⟨hp.1,fun i _ => hp.2 i⟩,hu,fun v hv e => h v hv ⟨e.1,fun i => e.2 i (zle _)⟩⟩
  intro j ih w hw hj
  obtain ⟨x,hx,tx,ex⟩ := fixBit (b:=0) hw (Sle.mp hj) (.inl rfl)
  have jx := tll (Sle.mp hj) tx.1
  obtain ⟨y,ty,by',gy⟩ := ih x hx (le_of_lt jx)
  have jy := tll jx ty.1
  obtain ⟨z,hz,tz,ez⟩ := fixBit (b:=1) by' jy (.inr rfl)
  have jz := tll jy tz.1
  obtain ⟨u,tu,bu,gu⟩ := ih z hz (le_of_lt jz)
  have liftT {a b : N M} (t : Tail j a b) : Tail (S j) a b :=
    ⟨t.1,fun i hi => t.2 i (le_of_lt (Sle.mp hi))⟩
  refine ⟨u,over (over tx (liftT ty)) (over tz (liftT tu)),bu,?_⟩
  intro v hv tv
  have zv := over (liftT tu) tv
  have yv := over tz zv
  rcases hv j (tll jy yv.1) with h0|h1
  · refine gy v hv ⟨yv.1,?_⟩
    intro i hi e
    rcases hi with rfl|h
    · exact (ty.2 _ (refl _) jx).symm.trans (ex.trans h0.symm)
    · exact yv.2 _ (Sle.mpr h) e
  · refine gu v hv ⟨tv.1,?_⟩
    intro i hi e
    rcases hi with rfl|h
    · exact (tu.2 _ (refl _) jz).symm.trans (ez.trans h1.symm)
    · exact tv.2 _ (Sle.mpr h) e

def Fits (G : M.obj) (n k w : N M) := k < lo w ∧ Good G n (S k) w
def block (G : M.obj) (n k : N M) := pick 0 (Smallest (Fits G n k))
theorem fits {G : M.obj} (hd : DenseCode M G) (n k : N M) :
    Smallest (Fits G n k) (block G n k) := by
  have hz : Inside (fun _ : N M => (0 : N M)) := graph_exists (Num.const _)
  have hb : Bin (tab (S k) (fun _ => 0)) := by
    intro i hi
    rw [lo_tab] at hi
    exact .inl (look_tab hz hi)
  obtain ⟨u,t,g⟩ := uniform hd n (S k) _ hb (by rw [lo_tab]; exact refl _)
  unfold Tail at t; rw [lo_tab] at t
  obtain ⟨w,h⟩ := least (P:=Fits G n k) (by unfold Fits Good Bin Tail Hit; fw)
    ⟨u,Sle.mp t.1,g⟩
  rwa [block,pick_spec h (fun _ s => s.eq h)]

theorem blockDef {i j : Γ → N M} (G : M.obj) (d : Num A i) (e : Num A j) :
    Num A (fun a => block G (i a) (j a)) := by
  unfold block
  apply Num.pick
  unfold Smallest Fits Good Bin Tail Hit
  fw

end IU633FO
