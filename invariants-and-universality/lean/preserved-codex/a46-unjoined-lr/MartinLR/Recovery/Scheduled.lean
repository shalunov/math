import MartinLR.Recovery.Attainment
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

open FirstJump
variable {F : Real M → M.obj} {E : Real M} {H : Real M → Prop} {o : AddressOrder M}
variable {g β C τ μ : Real M → Real M}

theorem closed_parameter (d : Region M P)
    (e : ∀ z, ¬P z → ∃ n, ∀ t, Agree z t n → ¬P t) :
    ∃ b, EffectivelyClosed b P := by
  let G := fun i => ∃ z, InCyl z i ∧ P z
  have g : LocalPred M G := by
    intro Γ A i v
    apply D.exR
    let r := RV.view (V.last A)
    exact (inCylD r v.up).and (d r)
  obtain ⟨y,q⟩ := sep M.omega (g (Num.norm (V.root M)))
  let b : Real M := ⟨y,fun _ h => ((q _).mp h).1⟩
  have p (i : N M) : bit b i = 1 ↔ G i := by
    rw [bit_one]
    change M.mem i.v y ↔ _
    rw [q,asN_v,and_iff_right i.ok]
  refine ⟨b,ec_closedCode.mpr ⟨G,(Check.eq (TLe.refl b) (kon 1)).congr p,?_⟩⟩
  intro z
  refine ⟨fun h n => ⟨z,own z n,h⟩,fun u => ?_⟩
  apply Classical.byContradiction
  intro w
  obtain ⟨n,t⟩ := e _ w
  obtain ⟨r,v,l⟩ := u n
  exact t r (agreeCyl v) l

def Scheduled (a : Fn M) (β C : Real M → Real M) (H : Real M → Prop) (z : Real M) :=
  let y := Coding.Internal.v a (evenPart (oddPart z)) (oddPart (oddPart z))
  Envelope (β y) (C y) H (evenPart z)

theorem schedule_closed (p : Producer F o H E i g β C τ μ)
    (h : Coding.Internal.Clock a) : ∃ b, EffectivelyClosed b (Scheduled a β C H) := by
  apply closed_parameter
  · intro Γ A z v
    obtain ⟨_,d⟩ := p.closed
    have y := Coding.Internal.vD (FnV.fixed h.inside) (evenD (oddD v)) (oddD (oddD v))
    exact envelopeD (ec_region d) (p.bases.graph y) (p.charts.graph y) (evenD v)
  intro z v
  obtain ⟨k,d⟩ := p.closed_family
    (Coding.Internal.v a (evenPart (oddPart z)) (oddPart (oddPart z))) (m:=evenPart z) v
  let b := ev (Coding.Internal.pos a k)
  refine ⟨ev (k +ₙ ev b),fun t w => ?_⟩
  obtain ⟨u,r⟩ := split_agree w
  obtain ⟨l,m⟩ := split_agree (r.mono (leQ ..))
  exact d _ _ (Coding.Internal.limit_local h l m) (u.mono (leP ..))

def AtBase (a : Fn M) (β C : Real M → Real M) (H : Real M → Prop) (x z : Real M) :=
  Scheduled a β C H (join (evenPart z) (join x (oddPart z)))

theorem at_base (a : Fn M) (β C : Real M → Real M) (H : Real M → Prop) (x s : Real M) :
    SectionAt (AtBase a β C H x) s =
      Envelope (β (Coding.Internal.v a x s)) (C (Coding.Internal.v a x s)) H := by
  funext z
  simp only [SectionAt,AtBase,Scheduled,even_join,odd_join]

theorem base_closed (p : Producer F o H E i g β C τ μ)
    (h : Coding.Internal.Clock a) :
    ∃ b, ∀ x, TLe b x → EffectivelyClosed x (AtBase a β C H x) := by
  obtain ⟨b,d⟩ := schedule_closed p h
  refine ⟨b,fun x v => ?_⟩
  let j := Reader.self x
  exact (j.even.weave ((Reader.fixed (TLe.refl x)).weave j.odd)).pull (ec_mono d v)
end Triangle
end MartinLR.Recovery
