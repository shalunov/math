import MartinLR.Recovery.Vary
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

open RR.Internal.Reading RR.Internal.Listing.Lottery.Shift
variable {I J K : Γ → N M} {C : Γ → Real M}

variable {P₀ : N M → N M → Real M → Real M → Prop} {X Y : Γ → Real M}

def InternalFamily (M : Model.{u}) (F : N M → N M → Real M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {I J : Γ → N M} {X Y : Γ → Real M},
    Num A I → Num A J → RV A X → RV A Y → D A (fun t => F (I t) (J t) (X t) (Y t))

def Adherent (F : N M → N M → Real M → Real M → Prop) (i j : N M) (x y : Real M) :=
  ∀ k, ∃ u v, Agree x u k ∧ Agree y v k ∧ F i j u v

def Avoids (F : N M → N M → Real M → Real M → Prop) (v : N M) :=
  ¬∃ x y, InCyl x (lo (hi (hi v))) ∧ InCyl y (hi (hi (hi v))) ∧ F (lo v) (lo (hi v)) x y

theorem avoidsD (p : InternalFamily M P₀) : LocalPred M (Avoids P₀) := by
  intro Γ A I v
  apply D.neg
  apply D.exR
  apply D.exR
  let x := (RV.view (V.last A)).up
  let y := RV.view (V.last A.up)
  exact (inCylD x v.up.up.hi.hi.lo).and ((inCylD y v.up.up.hi.hi.hi).and
    (p v.up.up.lo v.up.up.hi.lo x y))

theorem family_base (p : InternalFamily M P₀) :
    ∃ b : Real M, ∀ x, TLe b x → Check (bit x) (Avoids P₀) := by
  obtain ⟨y,q⟩ := sep M.omega (avoidsD p (Num.norm (V.root M)))
  let b : Real M := ⟨y,fun _ h => ((q _).mp h).1⟩
  refine ⟨b,fun x u => (Check.eq u (kon 1)).congr ?_⟩
  intro i
  rw [bit_one]
  change M.mem i.v y ↔ _
  rw [q,asN_v,and_iff_right i.ok]

theorem adherent_self (p : P₀ i j x y) : Adherent P₀ i j x y :=
  fun _ => ⟨x,y,(fun _ _ => rfl),(fun _ _ => rfl),p⟩

theorem cut_code (p : Check (bit x) (Avoids P₀)) (i : N M) :
    ∃ W, UniformOpen x W ∧ ∀ j y, OpenAt W j y ↔ ¬Adherent P₀ i j x y := by
  let u := fun j w => cp i (cp j (cp (Cyl x (lo w)) w))
  have c : Check (bit x) (fun v => Avoids P₀ (u (lo v) (hi v))) :=
    p.pre ((kon i).pair (ident.left.pair (((accessSelf x).cylinder ident.right.left).pair ident.right)))
  obtain ⟨W,d,g⟩ := check_real c
  have m (j w) : Mark W j w ↔ ¬∃ r s, InCyl r (Cyl x (lo w)) ∧ InCyl s w ∧ P₀ i j r s := by
    simpa only [Mark,u,Avoids,lo_cp,hi_cp] using g (cp j w)
  refine ⟨W,⟨_,emitAllPC d,registers W⟩,fun j y => ?_⟩
  constructor
  · rintro ⟨w,v,t⟩ h
    obtain ⟨r,s,a,b,e⟩ := h (lo w)
    have a₀ : InCyl r (Cyl x (lo w)) := by rw [cyl_eq a];exact own _ _
    exact (m _ _).mp v ⟨r,s,a₀,t.transfer b,e⟩
  intro h
  obtain ⟨k,v⟩ := Classical.not_forall.mp h
  refine ⟨Cyl y k,(m _ _).mpr ?_,own _ _⟩
  rw [show lo (Cyl y k) = k from lo_tab ..]
  exact fun ⟨r,s,a,b,e⟩ => v ⟨r,s,agreeCyl a,agreeCyl b,e⟩

end Triangle
end MartinLR.Recovery
