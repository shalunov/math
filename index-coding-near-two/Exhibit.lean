module

public import Shear

/-! Geometric index coding: the incidence graph and equivariant fits. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Index
open Module Spectral
variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]

variable {t : ℕ}

def transport (e : W ≃ₗ[F] V) (g : GroupOf F W) := (e.symm.trans g).trans e

lemma transport_trans (e : W ≃ₗ[F] V) (g h : GroupOf F W) :
    (transport e g).trans (transport e h) = transport e (g.trans h) := by
  ext x
  simp [transport]

lemma frame_transport (e : W ≃ₗ[F] V) (g : GroupOf F W) (A : Frame F W) :
    (A.move e).move (transport e g) = (A.move g).move e := by
  rw [Frame.move_trans, Frame.move_trans]
  rw [show e.trans (transport e g) = g.trans e by ext x; simp [transport]]

def translate {H : Type*} [AddCommGroup H] (e : W ≃ₗ[F] V) (u : Motion H F W) :
    Motion H F V where
  move x := transport e (u.move x)
  zero v := by simp [transport,u.zero]
  add a b v := by simp [transport,u.add]

def Tiny (A : Frame F V) (U : Motion (Hnk F t) F V) : Prop :=
  ∀ z a : F, ∃ B : Frame F V, B.size = t ∧ B.below A ∧
    (B.move (U.move (spike (2*t+1) z a))).below A

lemma Tiny.transport_right {A : Frame F W} {U : Motion (Hnk F t) F W}
    (h : Tiny A U) (e : W ≃ₗ[F] V) : Tiny (A.move e) (translate e U) := by
  intro z a
  obtain ⟨B,hB,h0,h1⟩ := h z a
  refine ⟨B.move e, (B.size_move e).trans hB, Frame.move_below e h0, ?_⟩
  unfold translate
  dsimp only
  rw [frame_transport]
  exact Frame.move_below e h1

def flipWith (U W : Motion (Hnk F t) F V) : GroupOf F V :=
  ((U.move (anti F t)).trans (W.move (-anti F t))).trans (U.move (anti F t))

theorem exhibit [FiniteDimensional F V] (A : Frame F V) (hs : A.size = t+1)
    (hd : 2*(t+1) ≤ finrank F V) :
    ∃ U W : Motion (Hnk F t) F V,
      Tiny A U ∧ Tiny A W ∧ A.cross (A.move (flipWith U W)) := by
  let C := Fin (finrank F V - 2*(t+1)) → F
  have hx : finrank F (Vec F t) = A.size := by simp [Vec,hs]
  have he : finrank F (Vec F t) + finrank F (Vec F t × C) = finrank F V := by
    simp only [C,Module.finrank_prod,hx,hs,finrank_pi,Fintype.card_fin]
    omega
  obtain ⟨e,he'⟩ := Frame.coordinates A hx he
  change (basic F t C).move e = A at he'
  let u : Motion (Hnk F t) F (Triple F t C) := Lower C t
  let w : Motion (Hnk F t) F (Triple F t C) := Upper C t
  have hu : Tiny (basic F t C) u := down_sub C
  have hw : Tiny (basic F t C) w := up_sub C
  rw [← he']
  refine ⟨translate e u, translate e w, hu.transport_right e, hw.transport_right e, ?_⟩
  have hh : flipWith (translate e u) (translate e w) = transport e (turn F t C) := by
    unfold flipWith translate
    dsimp only
    rw [transport_trans,transport_trans]
    rfl
  rw [hh,frame_transport]
  exact Frame.move_cross e (turn_cross C)

end Index
