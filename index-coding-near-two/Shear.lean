module

public import Hankel
public import Fit
public import Coordinates

/-! Two opposite copies of the additive Hankel matrix group. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 710000
noncomputable section
namespace Index
open Module Spectral Finset
variable {F : Type*} [Field F] {t : ℕ}

variable (C : Type*) [AddCommGroup C] [Module F C]

abbrev Triple (F : Type*) (t : ℕ) (C : Type*) := Vec F t × Vec F t × C
abbrev basic (F : Type*) [Field F] (t : ℕ) (C : Type*) [AddCommGroup C] [Module F C] :=
  Frame.standard F (Vec F t) (Vec F t × C)

def down (A : Hnk F t) : GroupOf F (Triple F t C) where
  toFun x := (x.1,x.2.1+hankel A x.1,x.2.2)
  invFun x := (x.1,x.2.1-hankel A x.1,x.2.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp [add_add_add_comm]
  map_smul' c x := by simp [smul_add]

def up (A : Hnk F t) : GroupOf F (Triple F t C) where
  toFun x := (x.1+hankel A x.2.1,x.2)
  invFun x := (x.1-hankel A x.2.1,x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp [add_add_add_comm]
  map_smul' c x := by simp [smul_add]

def Lower (t : ℕ) : Motion (Hnk F t) F (Triple F t C) where
  move := down C
  zero x := by simp [down,hankel_zero]
  add i j x := by simp [down,hankel_add,add_assoc,add_comm,add_left_comm]

def Upper (t : ℕ) : Motion (Hnk F t) F (Triple F t C) where
  move := up C
  zero x := by simp [up,hankel_zero]
  add i j x := by simp [up,hankel_add,add_assoc,add_comm,add_left_comm]

def turn (F : Type*) [Field F] (t : ℕ) (C : Type*) [AddCommGroup C] [Module F C] :
    GroupOf F (Triple F t C) :=
  ((down C (anti F t)).trans (up C (-anti F t))).trans (down C (anti F t))

lemma turn_apply (x y : Vec F t) (c : C) :
    turn F t C (x,y,c) = (-hankel (anti F t) y,hankel (anti F t) x,c) := by
  simp [turn,down,up,hankel_neg,anti_inv,add_assoc,add_comm,add_left_comm]

lemma turn_cross : (basic F t C).cross ((basic F t C).move (turn F t C)) := by
  constructor
  · rintro ⟨x,y,c⟩ h
    have hz : (y,c) = (0,0) := Frame.mem_X.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
    refine ⟨(0,-hankel (anti F t) x,0), Frame.mem_Y.mpr rfl,?_⟩
    change turn F t C _ = _
    rw [turn_apply,map_neg,anti_inv,neg_neg,map_zero]
  · rintro _ ⟨⟨x,y,c⟩,h,rfl⟩
    have hz : (y,c) = (0,0) := Frame.mem_X.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
    apply Frame.mem_Y.mpr
    change (turn F t C (x,0,0)).1 = 0
    simp [turn_apply]

variable [FiniteDimensional F C]

lemma down_sub (z a : F) :
    ∃ B : Frame F (Triple F t C), B.size = t ∧ B.below (basic F t C) ∧
      (B.move (down C (spike (2*t+1) z a))).below (basic F t C) := by
  obtain ⟨P,hs,hP⟩ := fixed_plane z a t
  refine ⟨Frame.extend (Vec F t × C) P, (Frame.size_extend P).trans hs,
    Frame.below_standard P, ?_, ?_⟩
  · rintro _ ⟨⟨x,y,c⟩,h,rfl⟩
    have hz : (y,c) = (0,0) := (Submodule.mem_bot F).mp h.2
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
    apply Frame.mem_X.mpr
    change (0 + hankel (spike (2*t+1) z a) x, (0:C)) = (0,0)
    rw [hP x h.1, add_zero]
  · rintro ⟨x,y,c⟩ h
    have hz : x = 0 := Frame.mem_Y.mp h
    subst x
    refine ⟨(0,y,c), ⟨P.Y.zero_mem,Submodule.mem_top⟩,?_⟩
    simp [down]

lemma up_sub (z a : F) :
    ∃ B : Frame F (Triple F t C), B.size = t ∧ B.below (basic F t C) ∧
      (B.move (up C (spike (2*t+1) z a))).below (basic F t C) := by
  obtain ⟨P,hs,hP⟩ := image_line z a t
  refine ⟨Frame.extend (Vec F t × C) P, (Frame.size_extend P).trans hs,
    Frame.below_standard P, ?_, ?_⟩
  · rintro _ ⟨⟨x,y,c⟩,h,rfl⟩
    exact Frame.mem_X.mpr ((Submodule.mem_bot F).mp h.2)
  · rintro ⟨x,y,c⟩ h
    have hz : x = 0 := Frame.mem_Y.mp h
    subst x
    refine ⟨(-hankel (spike (2*t+1) z a) y,y,c), ⟨P.Y.neg_mem (hP y),Submodule.mem_top⟩,?_⟩
    simp [up]

end Index
