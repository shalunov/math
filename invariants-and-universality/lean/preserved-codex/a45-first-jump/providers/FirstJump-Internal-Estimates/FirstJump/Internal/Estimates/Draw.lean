import FirstJump.Internal.Estimates.Pile
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Coding.Internal RR.Internal.Reading
variable {H : N M → Real M → N M → Fn M}

open RR.Internal RR.Internal.Listing
variable {R U b : N M} {cr : Coins R} {cu : Coins U}
  {F : N M → N M → N M → Real M → Prop}
  {I J K L : Γ → N M}

def three (M : Model.{u}) : N M := S (S 1)
variable {g : Lottery.Grid (three M) U}

theorem low₀ (M : Model.{u}) : (0 : N M) < three M := ltS.mpr (zle _)
theorem low₁ (M : Model.{u}) : (1 : N M) < three M := ltS.mpr (.inr (next _))
theorem low₂ (M : Model.{u}) : S (1 : N M) < three M := next _

theorem grid_three {a b : N M} (u : a < volume U (three M)) (v : b < volume U (three M))
    (x : g.get a 0 = g.get b 0) (y : g.get a 1 = g.get b 1)
    (z : g.get a (S 1) = g.get b (S 1)) : a = b := by
  apply g.lists.1 _ _ u v
  apply (g.lists.has u).eq (g.lists.has v)
  intro i l
  rcases ltS.mp l with e|f
  · rw [e];exact z
  rcases ltS.mp f with e|f
  · rw [e];exact y
  rw [anti (ltS.mp f) (zle _)]
  exact x

def draws (cu : Coins U) (F : N M → N M → N M → Real M → Prop)
    (g : Lottery.Grid (three M) U) (s i : N M) :=
  F i (g.get s 0) (g.get s 1) (point cu (g.get s (S 1)))

def drawn (cr : Coins R) (cu : Coins U) (F : N M → N M → N M → Real M → Prop)
    (y : Real M) :=
  F (Grid.digit cr (lane 0 y)) (Grid.digit cu (lane 1 y))
    (Grid.digit cu (lane (S 1) y)) (die y)

theorem Cells.drawsD (d : Cells F) (cu : Coins U) (g : Lottery.Grid (three M) U) :
    SeqDef M (draws cu F g) :=
  fun s i => d i (g.getD s (Num.const _)) (g.getD s (Num.const _))
    (pointD cu (g.getD s (Num.const _)))

theorem Cells.drawnD (d : Cells F) (cr : Coins R) (cu : Coins U) :
    Region M (drawn cr cu F) := fun y =>
  d (Grid.digitD cr (laneD (Num.const _) y)) (Grid.digitD cu (laneD (Num.const _) y))
    (Grid.digitD cu (laneD (Num.const _) y)) (laneD (Num.const _) y)

theorem draw_le (d : Cells F) (cu : Coins U) (R : N M) (g : Lottery.Grid (three M) U) :
    area (volume U (three M)) R (draws cu F g) ≤ norm₁ R U (tallyCells cu F) := by
  let f := fun w => cp (g.get (lo w) 0) (cp (hi w)
      (cp (g.get (lo w) 1) (Cyl (point cu (g.get (lo w) (S 1))) cu.width)))
  have v : Inside f := by
    let i := Num.norm (V.root M)
    exact graph_exists ((g.getD i.lo (Num.const _)).cp (i.hi.cp
      ((g.getD i.lo (Num.const _)).cp (cylD (pointD cu (g.getD i.lo (Num.const _)))
        (Num.const _)))))
  apply (area_card (d.drawsD cu g) _ _).le (d.all_card cu R) v
  · rintro _ ⟨s,i,u,⟨p,a⟩,rfl⟩
    simp only [f,lo_cp,hi_cp]
    exact ⟨_,_,g.good u (low₀ _),⟨_,_,a,⟨_,_,g.good u (low₁ _),
      ⟨_,rfl,p⟩,rfl⟩,rfl⟩,rfl⟩
  rintro _ _ ⟨s,i,u,_,rfl⟩ ⟨t,j,w,_,rfl⟩ e
  simp only [f,lo_cp,hi_cp] at e
  obtain ⟨x,h⟩ := cp_inj e
  obtain ⟨rfl,h'⟩ := cp_inj h
  obtain ⟨y,z⟩ := cp_inj h'
  have o := point_injective cu (g.good u (low₂ _)) (g.good w (low₂ _))
    (agreeCyl (by rw [z];exact IU821FO.own _ _))
  rw [grid_three u w x y o]

end FirstJump.Internal.Estimates
