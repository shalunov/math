import Directed.CompactWidths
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

variable {r₂ r₃ : Γ → Real M} {I : M.obj}

/-- One unpriced observation list. The length can depend on all inputs. -/
def listedAt (J : Real M → M.obj) (F : Obs M) (μ : Real M → Real M → Real M)
    (P B R T : Real M) (j n : N M) :=
  0 < n ∧ ∃ I, (∀ i, i < n → inFiber J B (join P R) T (entry M I i)) ∧
    CoversAt (μ R) j (unionClass F I n)

theorem listedD (g : DegreeMap J) (h : Coded F) (s : Sampler μ) (P : Real M)
    (b : RV A x) (r : RV A y) (t : RV A z) (j : Num A p) (n : Num A q) :
    D A (fun a => listedAt J F μ P (x a) (y a) (z a) (p a) (q a)) := by
  apply ((Num.const 0).lt n).and
  apply D.ex
  let w := V.last A
  apply D.and _ (h.covers s r.up j.up n.up w)
  apply D.allN
  let i := Num.norm (V.last A.up)
  let a := entryD w.up i
  let l := (RV.const P).join r.up.up
  exact (i.lt n.up.up).imp ((D.TLe b.up.up a).and
    (((g.1.graph a).eq (V.degree l)).and ((V.degree (a.join l)).eq (V.degree t.up.up))))

def possible (J : Real M → M.obj) (F : Obs M) (μ : Real M → Real M → Real M)
    (P B : Real M) (j n : N M) (R : Real M) :=
  0 < j → ∀ b, ∃ T, TLe b T ∧ listedAt J F μ P B R T j n

theorem possibleD (g : DegreeMap J) (h : Coded F) (s : Sampler μ) (P : Real M)
    (b : RV A x) (j : Num A p) (n : Num A q) (r : RV A y) :
    D A (fun a => possible J F μ P (x a) (p a) (q a) (y a)) := by
  apply ((Num.const 0).lt j).imp
  apply allR
  apply D.exR
  let t := RV.view (V.last A.up)
  exact (D.TLe (RV.view (V.last A)).up t).and
    (listedD g h s P b.up.up r.up.up t j.up.up n.up.up)

theorem possible_down (u : TLe C B) (v : possible J F μ P B j n R) :
    possible J F μ P C j n R := by
  intro a b
  obtain ⟨T,l,p,I,f,c⟩ := v a b
  exact ⟨T,l,p,I,fun i y => ⟨u.trans (f i y).1,(f i y).2⟩,c⟩

theorem one_size (ad : AD M) (g : DegreeMap J) (h : Coded F) (s : Sampler μ)
    (u : ∀ b, ∃ T, TLe b T ∧ ∃ n, listedAt J F μ P B R T j n) :
    ∃ n, possible J F μ P B j n R := by
  let L₀ := fun n b => ¬∃ T, TLe b T ∧ listedAt J F μ P B R T j n
  have d : ChoiceDef M L₀ := by
    intro Γ A _ _ n b
    apply D.neg
    apply D.exR
    let t := RV.view (V.last A)
    exact (D.TLe b.up t).and (listedD g h s P (RV.const B) (RV.const R) t (Num.const j) n.up)
  by_cases v : ∀ n, ∃ b, L₀ n b
  · obtain ⟨G,a⟩ := real_choice ad d v
    obtain ⟨T,l,n,t⟩ := u (bankTape M G)
    exact (a n ⟨T,(bank_le G n).trans l,t⟩).elim
  obtain ⟨n,l⟩ := not_forall.mp v
  exact ⟨n,fun _ b => byContradiction fun e => l ⟨b,e⟩⟩

end Observation

end Directed
