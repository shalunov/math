import MartinLR.Recovery.Stable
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

variable {F : N M → Real M → Prop}

/-- A closed subset of a Cantor tape covered by nested clopen tests with
variable use admits a single successful test. -/
theorem closed_modulus (a : ChoiceDef M F) (v : nested F)
    (q : Inside d) (l : ∀ i, Local (d i) (F i))
    (p : ∀ z, ¬OpenAt U j z → ∃ n, F n z) :
    ∃ n, ∀ z, ¬OpenAt U j z → F n z := by
  let T := fun n z => stage U j n z ∨ ∃ i, i ≤ n ∧ d i ≤ n ∧ F i z
  have t : ChoiceDef M T := by
    intro Γ A I C n z
    apply D.or (stageD (RV.const _) (Num.const _) n z)
    apply D.exN
    let i := Num.norm (V.last A)
    exact (i.le n.up).and ((((FnV.fixed q).call i).le n.up).and (a i z.up))
  have b (n) : Local n (T n) :=
    fun _ _ u => Or.imp (stageL _ _ _ _ _ u)
      (fun ⟨i,e,r,w⟩ => ⟨i,e,r,l i _ _ (u.mono r) w⟩)
  have c (m n) (e : m ≤ n) (z) : T m z → T n z :=
    Or.imp (stage_mono e _) (fun ⟨i,s,r,w⟩ => ⟨i,ll s e,ll r e,w⟩)
  have u (z) : ∃ n, T n z := by
    by_cases e : OpenAt U j z
    · obtain ⟨i,r⟩ := (covered ..).mp e
      exact ⟨i,.inl r⟩
    obtain ⟨i,r⟩ := p z e
    exact ⟨i +ₙ d i,.inr ⟨i,leP ..,leQ ..,r⟩⟩
  obtain ⟨n,r⟩ := bounded_stage t b c u
  refine ⟨n,fun z e => ?_⟩
  obtain ⟨i,s,_,w⟩ := (r z).resolve_left (fun h => e (stage_open _ h))
  exact v s _ w

theorem ae_modulus (a : ChoiceDef M F) (v : nested F)
    (q : Inside d) (l : ∀ i, Local (d i) (F i))
    (p : AE (fun z => ∃ n, F n z)) (j : N M) :
    ∃ n, Thin (fun z => ¬F n z) j := by
  obtain ⟨U,u,r⟩ := p j
  obtain ⟨n,h⟩ := closed_modulus (U:=U) (j:=j) a v q l
    (fun z e => not_not.mp (fun t => e (r z t)))
  exact ⟨n,U,u,fun z t => not_not.mp (fun e => t (h z e))⟩

theorem stable_finite (ad : AD M) (a : Strip i s) (k j : N M) :
    ∃ n, Thin (fun c => ¬∃ w, Common s k n c w) j := by
  let F := fun n c => ∃ w, Common s k n c w
  have t : ChoiceDef M F := by
    intro Γ A I C n c
    apply D.exN
    exact commonD s k n.up c.up (Num.norm (V.last A))
  have b : nested F := fun e _ ⟨w,h⟩ => ⟨w,common_grows h e⟩
  have d : Inside (ev (M:=M)) :=
    graph_exists ((Num.norm (V.root M)).add (Num.norm (V.root M)))
  apply ae_modulus t b d (fun _ _ _ p ⟨w,h⟩ => ⟨w,(common_local _ _ _ p) ▸ h⟩) _ j
  apply (image_ae ad a (random_ae s)).mono
  intro c h
  obtain ⟨y,u⟩ := move_total (evenPart c) (oddPart c) s
  obtain ⟨n,l⟩ := stable_at u (h y u) k
  exact ⟨n,_,l⟩

end Triangle
end MartinLR.Recovery
