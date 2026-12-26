import IUFixedMatrix
import IUFixedPool
import IUPullback

/-!
# Explicit ground graphs

The first four instances are ordinary Replacement. The last two are
Separation with all parameters bound, including the arithmetic table.
-/

set_option autoImplicit false
noncomputable section
namespace IU1082.Conventional
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet
open scoped Classical

namespace Graphs

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:30 " ∨ₘ " => either

def identityRep : Formula := (replaceBy fun i z => z ≐ₘ pack i i) 0
def stepRep : Formula :=
  (A fun o => A fun a => A fun b => replaceBy fun i z =>
    (i ≐ₘ o ∧ₘ z ≐ₘ pack i a) ∨ₘ (negation (i ≐ₘ o) ∧ₘ z ≐ₘ pack i b)) 0
def tagRep : Formula :=
  (A fun a => A fun s => replaceBy fun i z =>
    E fun v => pack i v ∊ₘ s ∧ₘ z ≐ₘ pack i (pack a v)) 0
def polarityRep : Formula :=
  (A fun o => A fun D => replaceBy fun i z =>
    (i ∊ₘ D ∧ₘ z ≐ₘ pack i (pack o i)) ∨ₘ
    (negation (i ∊ₘ D) ∧ₘ z ≐ₘ pack i i)) 0
def restrictSep : Formula :=
  (A fun X => A fun F => separate F fun z => Eb X fun x => E fun y => z ≐ₘ pack x y) 0
def indexSep : Formula :=
  (A fun w => A fun t => A fun a => A fun g =>
    separate w fun z => Eb w fun i => Eb w fun j =>
      pack (pack i j) z ∊ₘ t ∧ₘ Eb a fun x => Eb a fun y =>
        pack x i ∊ₘ g ∧ₘ pack y j ∊ₘ g ∧ₘ (i ≐ₘ j ∨ₘ x ∊ₘ y)) 0

def poles (D : ZFSet.{0}) : ZFSet.{0} :=
  graph fun i => if nat i ∈ D then pair (nat 0) (nat i) else nat i

end Graphs

open Graphs
def graphSentences : List Formula :=
  [identityRep, stepRep, tagRep, polarityRep, restrictSep, indexSep]

theorem graphClosed (s : Formula) (hs : s ∈ graphSentences) : s.Scoped 0 := by
  simp only [graphSentences, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

variable {M : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ graphSentences, s.Realize M []) (hw : ZFSet.omega ∈ M)

include P hM h

private theorem graph_eval (s : Formula) (hs : s ∈ graphSentences) :
    s.eval M [] := (realize_iff P (hM.base P) _ (graphClosed s hs)).mp (h s hs)

theorem graphRestrict_of_sentences :
    ∀ X ∈ M, ∀ F ∈ M, ZFSet.sep (fun z => ∃ x ∈ X, ∃ y, z = pair x y) F ∈ M := by
  have sep : ∀ X ∈ M, ∀ F ∈ M, ∃ T ∈ M, ∀ z ∈ M,
      z ∈ T ↔ z ∈ F ∧ ∃ x ∈ X, ∃ y ∈ M, z = pair x y :=
    graph_eval P hM h restrictSep (by simp [graphSentences])
  intro X hX F hF
  obtain ⟨T,hT,e⟩ := sep X hX F hF
  suffices T = ZFSet.sep (fun z => ∃ x ∈ X, ∃ y, z = pair x y) F by rwa [← this]
  refine ZFSet.ext fun z => ?_
  rw [mem_sep]
  constructor
  · intro hz
    obtain ⟨hf,x,hx,y,_,he⟩ := (e z (P.down hT hz)).mp hz
    exact ⟨hf,x,hx,y,he⟩
  · rintro ⟨hf,x,hx,y,rfl⟩
    have hp := P.down hF hf
    have hy := P.down (P.down hp (mem_pair.mpr (.inr rfl))) (mem_pair.mpr (.inr rfl))
    exact (e _ hp).mpr ⟨hf,x,hx,y,hy,rfl⟩

include hw

theorem identity_of_sentences : graph nat ∈ M := by
  have R : CheckFormula.Replace M (fun i z => z = pair i i) :=
    graph_eval P hM h identityRep (.head _)
  exact graph_of_replace P (hM.checkFragment P).toGroundBase hw _ nat R
    (fun i => P.down hw (nat_omega i)) (fun _ _ _ => Iff.rfl)

theorem step_of_sentences :
    ∀ a ∈ M, ∀ b ∈ M, graph (fun n => if n = 0 then a else b) ∈ M := by
  have R : ∀ o ∈ M, ∀ a ∈ M, ∀ b ∈ M, CheckFormula.Replace M (fun i z =>
      (i = o ∧ z = pair i a) ∨ (i ≠ o ∧ z = pair i b)) :=
    graph_eval P hM h stepRep (by simp [graphSentences])
  intro a ha b hb
  refine graph_of_replace P (hM.checkFragment P).toGroundBase hw _ _
    (R _ (P.down hw (nat_omega 0)) a ha b hb) (fun i => ?_) ?_
  · split <;> assumption
  intro i z _
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi, show nat i ≠ nat 0 from fun he => hi (nat_injective he)]

theorem tag_of_sentences :
    ∀ a ∈ M, ∀ s, graph s ∈ M → graph (fun n => pair a (s n)) ∈ M := by
  have R : ∀ a ∈ M, ∀ S ∈ M, CheckFormula.Replace M (fun i z =>
      ∃ v ∈ M, pair i v ∈ S ∧ z = pair i (pair a v)) :=
    graph_eval P hM h tagRep (by simp [graphSentences])
  intro a ha s hs
  have hm (i : ℕ) : s i ∈ M := by
    have hp := P.down hs ((mem_graph s i _).mpr rfl)
    exact P.down (P.down hp (mem_pair.mpr (.inr rfl))) (mem_pair.mpr (.inr rfl))
  have B := (hM.checkFragment P).toGroundBase
  refine graph_of_replace P B hw _ _ (R _ ha _ hs) (fun i => B.pair ha (hm i)) ?_
  intro i z _
  constructor
  · rintro ⟨v,_,hv,rfl⟩
    rw [(mem_graph s i v).mp hv]
  · exact fun e => ⟨s i,hm i,(mem_graph s i _).mpr rfl,e⟩

theorem negate_of_sentences : ∀ D ∈ M, poles D ∈ M := by
  have R : ∀ o ∈ M, ∀ D ∈ M, CheckFormula.Replace M (fun i z =>
      (i ∈ D ∧ z = pair i (pair o i)) ∨ (i ∉ D ∧ z = pair i i)) :=
    graph_eval P hM h polarityRep (by simp [graphSentences])
  intro D hD
  have B := (hM.checkFragment P).toGroundBase
  have hn := fun n => P.down hw (nat_omega n)
  refine graph_of_replace P B hw _ _ (R _ (hn 0) D hD) (fun i => ?_) ?_
  · split
    · exact B.pair (hn 0) (hn i)
    · exact hn i
  intro i z _
  by_cases hi : nat i ∈ D <;> simp [hi]

theorem coding_of_sentences (hp : ∀ s ∈ poolSentences, s.Realize M []) : Counted.Coding M := by
  obtain ⟨t,ht,et⟩ := pairTable P hM hp hw
  have S : ∀ w ∈ M, ∀ T ∈ M, ∀ a ∈ M, ∀ g ∈ M, ∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔
      z ∈ w ∧ ∃ i ∈ w, ∃ j ∈ w, pair (pair i j) z ∈ T ∧
        ∃ x ∈ a, ∃ y ∈ a, pair x i ∈ g ∧ pair y j ∈ g ∧ (i = j ∨ x ∈ y) :=
    graph_eval P hM h indexSep (by simp [graphSentences])
  intro a g ha hg
  obtain ⟨u,hu,eu⟩ := S _ hw _ ht _ ha _ hg
  suffices u = Counted.relationIndices a g by rwa [← this]
  apply ZFSet.ext
  intro z
  rw [Counted.relationIndices,mem_sep]
  constructor
  · intro hz
    obtain ⟨hz',i,hi,j,hj,hij,x,hx,y,hy,h₁,h₂,h₃⟩ := (eu _ (P.down hu hz)).mp hz
    obtain ⟨k,rfl⟩ := Pool.omega_cases hz'
    obtain ⟨m,rfl⟩ := Pool.omega_cases hi
    obtain ⟨n,rfl⟩ := Pool.omega_cases hj
    exact ⟨hz',m,n,congrArg nat ((et m n k).mp hij).symm,x,hx,y,hy,h₁,h₂,
      h₃.imp_left (fun e => nat_injective e)⟩
  · rintro ⟨hz,i,j,rfl,x,hx,y,hy,h₁,h₂,h₃⟩
    exact (eu _ (P.down hw hz)).mpr ⟨hz,_,nat_omega i,_,nat_omega j,(et i j _).mpr rfl,
      x,hx,y,hy,h₁,h₂,h₃.imp_left (congrArg nat)⟩

end IU1082.Conventional
