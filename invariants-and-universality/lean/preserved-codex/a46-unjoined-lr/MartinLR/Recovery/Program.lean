import MartinLR.Recovery.Scheduled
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

def Success (a : Fn M) (β C τ μ : Real M → Real M) (i : N M)
    (x z f : Real M) (e : N M) (s : Real M) :=
  let v := Coding.Internal.v a x s
  Shift s (join (μ v) z) ∧
    ∃ r, Finite.Implements (join f s) e (bit r) ∧ Inner (β v) (C v) (μ v) (τ v) r i

theorem success_def (p : Producer F o H E i g β C τ μ)
    (h : Coding.Internal.Clock a) (x z f : Real M) : ChoiceDef M (Success a β C τ μ i x z f) := by
  intro Γ A j s e l
  have v := Coding.Internal.vD (FnV.fixed h.inside) (RV.const x) l
  have u : RV A (fun t => μ (Coding.Internal.v a x (s t))) := p.minima.graph v
  apply D.and
  · simp only [Shift,Lift,even_join,odd_join]
    apply D.and
    · apply D.allN
      exact cellD (evenD (evenD l.up)) (oddD (evenD l.up)) (evenD u.up) (RV.const _)
        (Num.norm (V.last A))
    exact ((oddD u).v.eq (V.const _)).congr fun _ => ⟨Real.ext,fun v => v ▸ rfl⟩
  apply D.exR
  let r := RV.view (V.last A)
  exact (Program.implementsD ((RV.const _).join l.up) e.up r).and
    (innerD (p.bases.graph v.up) (p.charts.graph v.up) u.up (p.shifts.graph v.up) r (Num.const _))

theorem attained (p : Producer F o H E i g β C τ μ) (h : Coding.Internal.Clock a)
    (d : EffectivelyClosed x (AtBase a β C H x)) :
    ∃ z, MarkAt (Blocks LexLE o.Lex) x z ∧
      Positive (Allow x (Pulled (AtBase a β C H x)) z) ∧
      ∀ s, Allow x (Pulled (AtBase a β C H x)) z s →
        Shift s (join (μ (Coding.Internal.v a x s)) z) := by
  have m (s) : Least (Blocks LexLE o.Lex) (SectionAt (AtBase a β C H x) s)
      (μ (Coding.Internal.v a x s)) := by
    rw [at_base]
    exact (p.decode _).2.2
  obtain ⟨z,t,v,u⟩ := outer_shift o d (fun s _ =>
    ⟨_,random_down (Coding.Internal.join_le_v h.inside x s) (p.random _),m s⟩)
  refine ⟨z,t,v,fun s b => ?_⟩
  obtain ⟨r,_,l,q⟩ := u s b
  rwa [blocks_anti lex_anti o.antisymm _ _ ((m s).2 _ l.1) (l.2 _ (m s).1)]

def OuterSuccess (a : Fn M) (β C τ μ : Real M → Real M) (i : N M)
    (o : AddressOrder M) (F : Real M → M.obj) (x : Real M) :=
  ∃ z, MarkAt (Blocks LexLE o.Lex) x z ∧
    ∀ f, F x = degree f → ∃ e w, NearFull (Success a β C τ μ i x z f e) w

theorem outer_success (ad : AD M) (dc : DC M) (f : DegreeMap F) (growth : OnCone (Raises F))
    (p : Producer F o H E i g β C τ μ) (h : Coding.Internal.Clock a) :
    OnCone (OuterSuccess a β C τ μ i o F) := by
  obtain ⟨b,u⟩ := base_closed p h
  obtain ⟨c,q⟩ := Coding.Internal.degree a h.inside
  obtain ⟨d,l⟩ := p.selected.same
  obtain ⟨e,t⟩ := fair_adjoining ad dc f growth
  refine ⟨join (join b c) (join d e),fun x w => ?_⟩
  have w₁ := (join_l _ _).trans w
  have w₂ := (join_r _ _).trans w
  obtain ⟨z,v,r,k⟩ := attained p h (u x ((join_l _ _).trans w₁))
  refine ⟨z,v,fun y m => ?_⟩
  apply positive_program ad (success_def p h x z y) r
  apply AE.mono (t x ((join_r _ _).trans w₂))
  intro s u' t'
  let j := Coding.Internal.v a x s
  have hj : TLe d j := ((join_l _ _).trans w₂).trans
    ((join_l _ _).trans (Coding.Internal.join_le_v h.inside x s))
  obtain ⟨r',eq,a'⟩ := p.condition j
  have w' : degree r' = degree (join y s) := eq.symm.trans
    ((f.2.2 _ _ ((l j hj).symm.trans (q x ((join_r _ _).trans w₁) s))).trans (u' y m))
  obtain ⟨e',i'⟩ := Finite.compile ((degree_eq ..).mp w').1
  exact ⟨e',k s t',r',i',a'⟩
end Triangle
end MartinLR.Recovery
