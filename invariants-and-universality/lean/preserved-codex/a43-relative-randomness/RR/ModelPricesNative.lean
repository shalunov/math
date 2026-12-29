import RR.ModelTrialGood
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

variable {X Y : Γ → Real M → Real M} {W : Γ → Real M} {I J K L : Γ → N M}

def Tracks (A : Ctx M Γ) (X : Γ → Real M → Real M) :=
  ∀ {Δ : Type u} {B : Ctx M Δ} {r : Δ → Γ} {y : Δ → Real M}, B.Map A r →
    RV B y → RV B (fun t => X (r t) (y t))

theorem Tracks.up (u : Tracks A X) : Tracks A.up (fun t => X t.1) := by
  intro Δ B r y h v
  exact u (r:=fun t => (r t).1) (fun f l => h _ (.inr ⟨_,l,rfl⟩)) v

def codePrice (U V : Real M → Prop) (b d : N M) := ∀ k, ∃ n t s,
  Thin (fun x => U x ∧ ¬panel (cp n t) x) (plus b k) ∧
  Thin (fun x => panel (cp n s) x ∧ ¬V x) (plus b k) ∧
  Debit n (size (panel (cp n t)) n) (size (panel (cp n s)) n) (plus b k) (S (stretch d k))

theorem panel_local (n t : N M) : Local n (panel (cp n t)) := by
  have p := panelL (cp n t)
  rwa [lo_cp] at p

theorem price_iff (U W : Real M → Prop) (b d : N M) : Price U W b d ↔ codePrice U W b d := by
  have rep (P : Real M → Prop) (n) (a : Region M P) (u : Local n P) :
      ∃ t, P = panel (cp n t) := by
    obtain ⟨t,z⟩ := exact_mask a n
    refine ⟨t,?_⟩
    funext x
    apply propext
    rw [panel,lo_cp,hi_cp,z]
    exact ⟨fun h => ⟨x,rfl,h⟩,from_slice u⟩
  constructor
  · intro h k
    obtain ⟨n,P,Q,p,l,q,v,s,t,w⟩ := h k
    obtain ⟨y,rfl⟩ := rep P n p l
    obtain ⟨z,rfl⟩ := rep Q n q v
    exact ⟨n,y,z,s,t,w⟩
  intro h k
  obtain ⟨n,t,s,u,v,w⟩ := h k
  exact ⟨n,_,_,panelR _,panel_local _ _,panelR _,panel_local _ _,u,v,w⟩

theorem sizePanelD (i : Num A I) (n : Num A J) :
    Num A (fun z => size (panel (I z)) (J z)) := by
  apply countD (P:=fun z => slice (panel (I z)) (J z))
  apply D.exR
  let w := (Num.norm (V.last A)).up
  let x := RV.view (V.last A.up)
  exact (w.eq (cylD x n.up.up)).and (panelD i.up.up x)

theorem debitD {F : Γ → N M} (n : Num A I) (x : Num A J) (y : Num A K) (b : Num A L)
    (a : Num A F) : D A (fun z => Debit (I z) (J z) (K z) (L z) (F z)) :=
  (stretchD x b).le ((stretchD y b).add (stretchD a n))

theorem coverD {F : Γ → Real M → Prop} (i : Num A I)
    (h : D A.up.up (fun z => F z.1.1 (view M z.2))) :
    D A (fun z => Thin (F z) (I z)) := by
  apply D.exR
  let u := RV.view (V.last A)
  apply D.and (boundD u i.up)
  apply allR
  exact h.imp (openD u.up i.up.up (RV.view (V.last A.up)))

theorem priceD (u : Tracks A X) (v : Tracks A Y) (c : RV A W) (b : Num A I) (d : Num A J) :
    D A (fun z => Price (fun x => OpenAt (W z) 0 (X z x))
      (fun x => OpenAt (W z) 0 (Y z x)) (I z) (J z)) := by
  simp only [price_iff]
  apply D.allN
  apply D.exN
  apply D.exN
  apply D.exN
  let k := (Num.norm (V.last A)).up.up.up
  let n := (Num.norm (V.last A.up)).up.up
  let t := (Num.norm (V.last A.up.up)).up
  let s := Num.norm (V.last A.up.up.up)
  let r := b.up.up.up.up.add k
  let y := RV.view (V.last A.up.up.up.up.up)
  apply D.and
  · apply coverD r
    have z := u (B:=A.up.up.up.up.up.up) (r:=fun z => z.1.1.1.1.1.1)
      (fun _ h => .inr ⟨_,.inr ⟨_,.inr ⟨_,.inr ⟨_,.inr ⟨_,.inr ⟨_,h,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩) y
    exact (openD c.up.up.up.up.up.up (Num.const _) z).and (panelD (n.cp t).up.up y).neg
  apply D.and
  · apply coverD r
    have z := v (B:=A.up.up.up.up.up.up) (r:=fun z => z.1.1.1.1.1.1)
      (fun _ h => .inr ⟨_,.inr ⟨_,.inr ⟨_,.inr ⟨_,.inr ⟨_,.inr ⟨_,h,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩) y
    exact (panelD (n.cp s).up.up y).and (openD c.up.up.up.up.up.up (Num.const _) z).neg
  exact debitD n (sizePanelD (n.cp t) n) (sizePanelD (n.cp s) n) r
    (stretchD d.up.up.up.up k).s

end Shift
end Lottery
end Listing
end RR.Internal
