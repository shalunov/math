import IU4102GluedBoard

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU311Internal IU4101RawPayload
open IU4101BottomBoard IU4101ZeroPrefix Classical
noncomputable section
namespace IU4102.Native
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] instRosterMem
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {X Y B T x y f g p q z₀ d v j k i a w I z o e N₀ h c₀ c₁ p₀ p₁ e₀ e₁ q₀ q₁ V₀ V₁ : M.obj}

def BottomClean (z₀ P X : M.obj) :=
  Injects M M.omega (read M X z₀) ∧
    ∀ m, M.mem m M.omega →
      InPool M P (IU4101ProductRows.zeroEncode (read M (read M X z₀) m)).v

def CleanPair (z₀ k c₀ c₁ P X Y : M.obj) :=
  BottomClean z₀ P X ∧ BottomClean z₀ P Y ∧
  ∀ m n, M.mem m M.omega → M.mem n M.omega →
    read M (read M X z₀) m = read M (read M Y z₀) n →
    ((IU4102.void k ∧ SharedIndex c₀ c₁ m n) ∨ (¬ IU4102.void k ∧ m = n))

theorem BottomLine.readAt (rx : RawAddressData M.omega a X)
    (gb : RealRoster M.omega B) (bx : BottomLine z₀ f X B)
    {m l : M.obj} (gf : IU4103.maps f M.omega M.omega) (ml : IU4102.val f m l) :
    read M B l = read M (read M X z₀) m := by
  obtain ⟨r,xr,mr⟩ := (bx _ _ _ ml).mp (legal_read_old gb (IU4103.typed gf ml).2)
  rw [read_old rx.family xr]
  exact (read_old (rx.roster xr) mr).symm

variable {P : M.obj}

theorem CleanPair.glued (H : IU4102.ZF M.obj)
    (lay : BottomLayout M.omega k c₀ c₁ f g)
    (rx : RawAddressData M.omega a X) (ry : RawAddressData M.omega a Y)
    (gb : RealRoster M.omega B) (bx : BottomLine z₀ f X B) (by' : BottomLine z₀ g Y B)
    (clean : CleanPair z₀ k c₀ c₁ P X Y) :
    Injects M M.omega (rosterArray B) ∧
      ∀ l, M.mem l M.omega → InPool M P (read M (rosterArray B) l) := by
  obtain ⟨⟨ix,px⟩,⟨iy,py⟩,shared⟩ := clean
  have cross {m n l r} (ml : IU4102.val f m l) (nr : IU4102.val g n r)
      (eq : read M B l = read M B r) : l = r := by
    rw [bx.readAt rx gb lay.left ml,by'.readAt ry gb lay.right nr] at eq
    exact IU4103.unique lay.right (lay.common _ _ _ ml
      (shared m n (IU4103.typed lay.left ml).1 (IU4103.typed lay.right nr).1 eq)) nr
  constructor
  · intro l r lw rw' eq
    have inj := rosterArray_inj H gb gb l r lw rw' eq
    rcases lay.covers _ lw with ⟨m,ml⟩|⟨m,ml⟩ <;> rcases lay.covers _ rw' with ⟨n,nr⟩|⟨n,nr⟩
    · rw [bx.readAt rx gb lay.left ml,bx.readAt rx gb lay.left nr] at inj
      cases ix m n (IU4103.typed lay.left ml).1 (IU4103.typed lay.left nr).1 inj
      exact IU4103.unique lay.left ml nr
    · exact cross ml nr inj
    · exact (cross nr ml inj.symm).symm
    rw [by'.readAt ry gb lay.right ml,by'.readAt ry gb lay.right nr] at inj
    cases iy m n (IU4103.typed lay.right ml).1 (IU4103.typed lay.right nr).1 inj
    exact IU4103.unique lay.right ml nr
  intro l lw
  rw [(rosterArray_spec _).2 _ lw]
  rcases lay.covers _ lw with ⟨m,ml⟩|⟨m,ml⟩
  · rw [bx.readAt rx gb lay.left ml]
    exact px m (IU4103.typed lay.left ml).1
  rw [by'.readAt ry gb lay.right ml]
  exact py m (IU4103.typed lay.right ml).1

#print axioms CleanPair.glued
end IU4102.Native
