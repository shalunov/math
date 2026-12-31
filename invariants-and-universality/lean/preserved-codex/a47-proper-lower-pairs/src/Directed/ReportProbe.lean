import Directed.ReportTrial
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900
open LeastPredecessor.Internal IU8114.Finite FirstJump.Minima.Internal _root_.Edge
variable {T₀ : N M → N M → Real M → Prop}
variable {ρ : Real M → Real M → Prop}
variable {φ ψ : Real M → Real M}

def spanOK (a : Fn M) (φ : Real M → Real M) :=
  ∀ X Y n, Agree X Y (a n) → Agree (φ X) (φ Y) n

theorem probe_write (h : spanOK b ψ) (r : runReport e φ ψ V Z) (i w : N M) (p : Shift.panel w Z) :
    ∃ t, probeAt e φ ψ a b (cp i w) t V := by
  obtain ⟨Y,v,rfl⟩ := r
  let m := plus (cp i w) (b (lo w))
  obtain ⟨s,u⟩ := LeastPredecessor.Internal.Runs.prefix v m
  let c := cp s (Cyl Y m)
  refine ⟨plus (S c) (plus (a s) (b (lo w))),c,tll (next _) (leP _ _),?_⟩
  simp only [c,lo_cp,hi_cp]
  have z := sample_agrees Y m
  exact ⟨ll (leP _ _) (leQ _ _),ll (leQ _ _) (leQ _ _),u.change z,
    panelL _ _ _ (h _ _ _ (LeastPredecessor.Internal.weave (same _ _) (z.mono (leQ _ _)))) p⟩

theorem probe_total (h : spanOK b ψ) (r : frequent (probeAt e φ ψ a b) f V) :
    ∃ Z, runReport e φ ψ V Z ∧ ¬rejects (fun i => lo (f i)) Z := by
  have s (i) : ∃ t Y, writes e (φ V) t (S i) Y := by
    obtain ⟨j,u,_,_,_,_,v,_⟩ := r i
    exact ⟨_,_,fun _ h => v _ (tll h (ll (Sle.mpr u) (ll (cpL _ _) (leP _ _))))⟩
  obtain ⟨Y,g⟩ := CohenInternal.runs_from_prefixes s
  refine ⟨ψ (join V Y),⟨Y,g,rfl⟩,?_⟩
  rintro ⟨i,p⟩
  obtain ⟨j,u,w,_,_,_,v,t⟩ := r i
  simp only [hi_cp] at v t
  exact p j u (panelL _ _ _ (h _ _ _ (LeastPredecessor.Internal.weave (same _ _)
    (flip ((v.unique g).mono (leQ _ _))))) t)

theorem runReport_probe (e : N M) (h : Scan X φ) (g : Scan X ψ)
    (p : MapD φ) (q : MapD ψ) : ∃ D, Probe X (runReport e φ ψ) D := by
  obtain ⟨u,a,v,l⟩ := h
  obtain ⟨w,b,y,k⟩ := g
  refine ⟨probeAt e φ ψ a b,?_,runReportD e p q,fun _ _ _ => runReport_unique,
    fun _ _ => probe_write k,fun _ _ => probe_total k⟩
  constructor
  · rintro _ _ _ _ c ⟨z,o,r,s,t,d⟩
    exact ⟨z,o,r,s,t.localize (l _ _ _ (c.mono r)),panelL _ _ _
      (k _ _ _ (LeastPredecessor.Internal.weave (c.mono s) (same _ _))) d⟩
  · rintro _ _ _ c _ ⟨z,o,r,s,t,d⟩
    exact ⟨z,tll o c,ll r c,ll s c,t,d⟩
  unfold probeAt
  apply checkSome _ ident.right.left
  have z := Digits.word (ident (o:=bit X)).left.right.right
  have m := y.ap (ident (o:=bit X)).left.left.right.left
  exact (Check.le (v.ap ident.right.left) ident.left.right.left).both
    ((Check.le m ident.left.right.left).both
      ((writesPC e (u z) ident.right.left (ident.left.left.add m) (Digits.word ident.right.right)).both
        (check_panel (w (z.weave (Digits.word ident.right.right))) ident.left.left.right)))

end Game

end Observation

end Directed
