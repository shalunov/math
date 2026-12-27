import IU225Numbering
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Necessity
open IU225.Avoid IU225.Shuffle IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {A B : ListCode M} {a b c d E F H Z : M.obj} {q x y z i j : N M}

variable {U s t : M.obj} {g : Fn M}
def used (M : Model.{u}) (H : M.obj) :=
  collect M (fun x => ∃ q s, Active M H q s ∧ Has s x)
theorem used_iff :
    Has (used M H) x ↔ ∃ q s, Active M H q s ∧ Has s x :=
  collect_spec (P:=fun x => ∃ q s, Active M H q s ∧ Has s x)
    (by unfold Active Has; fd) _

def Assign (B : ListCode M) (H d : M.obj) :=
  ∀ q s, Active M H q s → ∀ i, Has s i → val M d i = slot B H q s

namespace Data
variable (h : Data A B F H)
include h

theorem assign (pair : TwoReals M) : ∃ d, Assign B H d := by
  let R := fun i y => ∃ q s, Active M H q s ∧ Has s i ∧ slot B H q s = y
  obtain ⟨d,e⟩ := code (M:=M) (f:=fun i => pick 0 (R i)) (by
    apply Num.pick
    unfold R Active Has
    repeat' first | with_reducible apply slotN | fo4)
  refine ⟨d,?_⟩
  intro q s hs i hi
  rw [e]
  apply pick_spec (p:=R i) (show R i (slot B H q s) from ⟨q,s,hs,hi,rfl⟩)
  rintro y ⟨w,t,ht,u,rfl⟩
  obtain ⟨rfl,rfl⟩ := h.unique pair ht hs u hi
  rfl

theorem routes (pair : TwoReals M) (e : Assign B H d) :
    Routing A B (used M H) d := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i u
    obtain ⟨_,_,s,t⟩ := used_iff.mp u
    exact h.sub s t
  · intro i u
    obtain ⟨_,_,s,t⟩ := used_iff.mp u
    rw [e _ _ s _ t]
    exact h.position pair s
  · intro i u
    obtain ⟨_,_,s,t⟩ := used_iff.mp u
    rw [e _ _ s _ t,slot,lo_cp]
    exact h.legal pair s t
  · intro y hy
    obtain ⟨s,hs,f⟩ := h.named pair hy
    obtain ⟨i,hi⟩ := h.nonempty hs
    exact ⟨i,used_iff.mpr ⟨_,_,hs,hi⟩,(e _ _ hs i hi).trans f⟩
  · intro y hy
    obtain ⟨n,k⟩ := h.heads.bound _ hy.2.1
    obtain ⟨v,r⟩ := code (M:=M) (f:=fun i => i) (by fd)
    refine ⟨n,v,?_,by rw [r]; exact fun _ _ _ _ t => t⟩
    rintro i ⟨u,f⟩
    obtain ⟨q,s,hs,a⟩ := used_iff.mp u
    have l : lo y = q := by rw [← f,e _ _ hs _ a,slot,lo_cp]
    rw [r]; exact k _ (l.symm ▸ hs) i a

theorem stable (p : Perm A g) (hx : Has (used M H) x) :
    Has (used M H) (g x) := by
  obtain ⟨q,s,hs,a⟩ := used_iff.mp hx
  obtain ⟨t,ht,k⟩ := h.move p hs
  exact used_iff.mpr ⟨q,t,ht,(k x (h.sub hs a)).mp a⟩

theorem sameFibre (pair : TwoReals M) (e : Assign B H d) (p : Perm A g)
    (hx : Has (used M H) x) (hy : Has (used M H) y) (w : val M d x = val M d y) :
    val M d (g x) = val M d (g y) := by
  obtain ⟨q,s,hs,a⟩ := used_iff.mp hx
  obtain ⟨l,b,hb,c⟩ := used_iff.mp hy
  rw [e _ _ hs _ a,e _ _ hb _ c] at w
  obtain ⟨rfl,rfl⟩ := h.slot_unique pair hs hb w
  obtain ⟨t,ht,k⟩ := h.move p hs
  rw [e _ _ ht _ ((k x (h.sub hs a)).mp a),e _ _ ht _ ((k y (h.sub hs c)).mp c)]

theorem sameRow (e : Assign B H d) (p : Perm A g) (hx : Has (used M H) x) :
    lo (val M d (g x)) = lo (val M d x) := by
  obtain ⟨q,s,hs,a⟩ := used_iff.mp hx
  obtain ⟨t,ht,k⟩ := h.move p hs
  rw [e _ _ hs _ a,e _ _ ht _ ((k x (h.sub hs a)).mp a),slot,slot,lo_cp,lo_cp]
end Data

end IU225.Necessity
