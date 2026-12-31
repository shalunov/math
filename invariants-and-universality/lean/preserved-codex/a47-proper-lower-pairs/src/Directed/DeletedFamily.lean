import Directed.DisjointLists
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

variable {O : Real M} {d : Design M}

/-- Delete the degrees named by an arbitrary internally finite list.
The bound m can be nonstandard. -/
def remainder (J : Real M → M.obj) (F : Obs M) (P B R O : Real M)
    (m : N M) (I : M.obj) : FullClass M :=
  fun E => ∀ X, inFiber J B (join P R) O X →
    (∀ l, l < m → degree X ≠ degree (entry M I l)) → F X E

theorem avoids (h : copies J F σ n j B (join P R) O) (m : N M) (I : M.obj) :
    CoversAt σ j (remainder J F P B R O m I) := by
  obtain ⟨a,L,d,_,_,v,u,p⟩ := h
  let G := fun l k => ∃ i, i < a ∧ degree (L i k) = degree (entry M I l)
  have g : SeqDef M G := by
    intro Γ A l k r s
    apply D.exN
    let i := Num.norm (V.last A)
    exact (i.lt (Num.const _)).and
      ((V.degree (d i s.up)).eq (V.degree (entryD (V.const I) r.up)))
  let f := fun l => minim (G l)
  have e : Inside f := graph_exists (minD (P:=fun z => G (asN M z))
    (g (Num.norm (V.root M)).up (Num.norm (V.last _))))
  obtain ⟨w,t⟩ := finite_bound e m
  refine CoversAt.mono ?_ (p (S w))
  intro E _ r i b
  apply r _ (v _ b _)
  intro l q y
  have z : G l (f l) := (min_spec (SeqDef.row g l) ⟨S w,i,b,y⟩).1
  obtain ⟨o,c,x⟩ := z
  have h := (u o c i b _ _ (x.trans y.symm)).2
  exact nlt (t l q) (h.symm ▸ next w)

theorem deletion (e : Same (family J F P B R O) (law σ))
    (h : ∀ j, 0 < j → copies J F σ (w₀ j) j B (join P R) O)
    (m : N M) (I : M.obj) : Same (remainder J F P B R O m I) (law σ) := by
  have v := all_precisions (fun j p => avoids (h j p) m I)
  intro E l
  exact ⟨v E l,fun g X t _ => (e E l).mpr g X t⟩

end Observation

end Directed
