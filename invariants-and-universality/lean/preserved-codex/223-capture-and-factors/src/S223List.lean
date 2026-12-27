import IU222ZeroOne
open IU16410 IU823FO IU821FO IU222FO IU221FO Classical
noncomputable section
namespace IU223FO.Lists
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z e B : M.obj} {n m w b : N M}

/-- A missed entry, with the original OnList quantifier over an
independent redraw of the entire complementary row set. -/
def Miss (M : Model.{u}) (I B r y : M.obj) :=
  M.mem y (read M B r) ∧ ¬∃ F, Head M I F ∧ OnList M I F B r y

def Bad (M : Model.{u}) (I B r : M.obj) := ∃ y, Miss M I B r y

theorem missD {r y : Γ → M.obj} (I B : M.obj) (u : V A r) (v : V A y) :
    D A (fun t => Miss M I B (r t) (y t)) := by
  unfold Miss OnList
  fl222

theorem badD {r : Γ → M.obj} (I B : M.obj) (u : V A r) :
    D A (fun t => Bad M I B (r t)) :=
  D.ex (missD I B u.up (V.last _))

theorem list_total (l : RealList M I B) (p : Rows M I r) (u : Bad M I B r) :
    ∃ w : Real M, Complete w (read M B r) ∧
      ∀ y, Item w 0 y → Miss M I B r y.v := by
  obtain ⟨g,s,q⟩ := l.1 r p
  obtain ⟨z,m⟩ := u
  obtain ⟨n,hn⟩ := (q z).mp m.1
  obtain ⟨j,x,a⟩ := s.1 _ hn
  obtain ⟨_,rfl⟩ := op_inj (M:=M) a
  let R := fun i : N M =>
    if i = 0 then x else
      if M.mem (read M g (pred i).v) (read M B r) then view M (read M g (pred i).v) else x
  have mem (i : N M) : M.mem (R i).v (read M B r) := by
    unfold R; split
    · exact m.1
    split
    next h =>
      obtain ⟨w,hw⟩ := (q _).mp h
      obtain ⟨_,y,b⟩ := s.1 _ hw
      obtain ⟨_,eq⟩ := op_inj (M:=M) b
      rw [eq,view_eq,←eq]; exact h
    next => exact m.1
  have surj (y : Real M) (h : M.mem y.v (read M B r)) : ∃ i, R i = y := by
    obtain ⟨w,hw⟩ := (q _).mp h
    exact ⟨S w,by simp only [R,ite_eq_right (sn w),pred_s,seq_read s w hw,ite_eq_left h,view_eq]⟩
  let P := fun i k => bit (R (lo i)) (hi i) = k
  obtain ⟨w,b⟩ := mark_set P (by
    apply Num.eq
    apply bitD
    · unfold R RV
      simp only [apply_ite Real.v]
      repeat' first | with_reducible apply V.ite | jl1
    · jl
    · jl)
  have ok (i) : Item w i (R i) := by
    intro j k
    simp only [b,P,lo_cp,hi_cp]
  refine ⟨w,⟨fun i => ⟨_,ok i,mem i⟩,?_⟩,?_⟩
  · intro y h
    obtain ⟨i,rfl⟩ := surj _ h
    exact ⟨i,ok _⟩
  intro y h
  have eq := item_unique h (ok 0)
  rw [eq,show R 0 = x from ite_eq_left rfl]
  exact m

end IU223FO.Lists
