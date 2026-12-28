import IU13BProjectionPress

namespace IU13B1.Projection
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}


theorem diagonal (d : M.Ordinal κ) (u : Ultra M κ μ) (o : Normal M κ μ)
    (i : M.mem n κ) (m : M.Map g T μ) :
    ∃ B, M.mem B μ ∧ ∀ x, M.mem x B → ∀ t, M.mem t T → M.Map t n x → M.mem x (M.app g t) := by
  obtain ⟨A,z⟩ := M.cut κ (push T (push n (M.env g)))
    (fun s => ∃ t Y, M.mem t (s 1) ∧ M.Map t (s 2) (s 0) ∧ M.atPair (s 3) t Y ∧
      ¬ M.mem (s 0) Y) (by sets16410)
  change ∀ x, M.mem x A ↔ M.mem x κ ∧ ∃ t Y, M.mem t T ∧ M.Map t n x ∧ M.atPair g t Y ∧
    ¬ M.mem x Y at z
  rcases u.decide A (fun _ h => ((z _).mp h).1) with a|⟨B,b,s⟩
  · exfalso
    obtain ⟨_,r⟩ := M.relate A T (push n (M.env g))
      (fun s => M.Map (s 1) (s 2) (s 0) ∧ ∃ Y, M.atPair (s 3) (s 1) Y ∧ ¬ M.mem (s 0) Y)
      (by sets16410)
    change M.Rel _ _ _ (fun x t => M.Map t n x ∧ ∃ Y, M.atPair g t Y ∧ ¬ M.mem x Y) at r
    obtain ⟨f,j,e⟩ := select r (by
      intro x k
      obtain ⟨_,t,Y,v,w,p,l⟩ := (z _).mp k
      exact ⟨t,v,w,Y,p,l⟩)
    obtain ⟨B,b,s,l⟩ := press_rows d u o i a j (fun _ h => (e _ h).1)
    obtain ⟨x,h,_⟩ := u.free _ b κ
    obtain ⟨C,c,p,q⟩ := u.inter _ _ b (m.2 _ (j.2 _ (s _ h)).1).1
    obtain ⟨y,k,_⟩ := u.free _ c x
    obtain ⟨_,Y,v,w⟩ := e _ (s _ (p _ k))
    exact w ((map_at m v) ▸ (show M.mem y (M.app g (M.app f y)) from by
      rw [←l x y h (p _ k)]; exact q _ k))
  exact ⟨B,b,fun x h t v w => Classical.byContradiction fun l =>
    s x h ((z _).mpr ⟨u.sets _ b _ h,t,_,v,w,(m.2 _ v).2,l⟩)⟩

def Rising (M : ZFCModel.{0}) (s n κ : M.obj) :=
  M.Map s n κ ∧ ∀ i j a b, M.atPair s i a → M.atPair s j b → M.mem i j → M.mem a b

def Solid (M : ZFCModel.{0}) (n R U : M.obj) :=
  ∀ s t, Rising M s n U → Rising M t n U → (M.mem s R ↔ M.mem t R)

def Ramsey (M : ZFCModel.{0}) (n μ : M.obj) :=
  ∀ R, ∃ U, M.mem U μ ∧ Solid M n R U

end IU13B1.Projection
