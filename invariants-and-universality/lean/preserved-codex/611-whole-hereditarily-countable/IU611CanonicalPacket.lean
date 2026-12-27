import IU611FixedPacket

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

theorem exactArchiveOD (oa : OD M w w a) (h : ∀ x, M.mem x a → Expressible M x) :
    ∃ u, ExactArchive M u a ∧ OD M w w u := by
  let P := fun x i => M.Ordinal i ∧ Interpret M i x ∧ ∀ j, M.mem j i → ¬ Interpret M j x
  have tot (x) (hx : M.mem x a) : ∃ i, P x i ∧ ∀ j, P x j → j = i := by
    obtain ⟨i,o,e,l⟩ := leastOrd (P:=fun i => Interpret M i x)
      (by apply L.D.interpret <;> repeat' foStep) (h _ hx)
    exact ⟨_,⟨o,e,l⟩,fun _ k => leastUnique k.1 o k.2.1 e k.2.2 l⟩
  obtain ⟨u,hu⟩ := replace a (R:=P)
    (by unfold P;repeat' first | apply L.D.interpret | foStep) tot
  refine ⟨u,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro i hi
    obtain ⟨_,_,o,_⟩ := (hu _).mp hi
    exact o
  · intro x
    constructor
    · intro hx
      obtain ⟨_,e,_⟩ := tot _ hx
      exact ⟨_,(hu _).mpr ⟨_,hx,e⟩,e.2.1⟩
    rintro ⟨_,hi,k⟩
    obtain ⟨_,hx,_,e,_⟩ := (hu _).mp hi
    exact e.unique k ▸ hx
  · intro i hi
    obtain ⟨_,_,_,e,_⟩ := (hu _).mp hi
    exact ⟨_,e⟩
  apply odFrom oa (P:=fun a u => ∀ i, M.mem i u ↔ ∃ x, M.mem x a ∧ P x i)
  · intro α Δ A U ha hu;unfold P;repeat' first | apply L.Pure.interpret | pureStep
  exact fun _ => ⟨fun v => z.ext _ _ (fun i => (v i).trans (hu i).symm),fun e => e.symm ▸ hu⟩

theorem keptTag (oa : OD M w w a) (ob : OD M w w b) (t : Tag M a b u) : OD M w w u := by
  apply odFromTwo oa ob (P:=Tag M)
  · intro α Δ A B U ha hb hu;exact L.Pure.tag ha hb hu
  exact fun _ => ⟨fun k => k.unique t,fun e => e.symm ▸ t⟩

theorem keptPacket (h : SyntaxTree M d b l f n) (ob : OD M w w b) (ol : OD M w w l)
    (of' : OD M w w f) (on' : OD M w w n) :
    ∃ u, Ordinals M u ∧ Packet M u d b l f n ∧ OD M w w u := by
  obtain ⟨o,_,p,_,_,sub,nb,g,leaf,_⟩ := h
  have e (s) (hs : M.mem s b) := wordExpress o (p _ hs)
  obtain ⟨_,i,oi⟩ := exactArchiveOD ob e
  obtain ⟨_,j,oj⟩ := exactArchiveOD ol (fun _ hs => e _ (sub _ hs))
  obtain ⟨_,m,om⟩ := exactArchiveOD on' (fun _ hs => e _ (nb _ hs))
  obtain ⟨_,k,ok⟩ := exactArchiveOD of' (by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := g.1 _ hx
    exact (e _ (sub _ hs)).ordered (wordExpress (omegaOrdinal M) (leaf _ hs).1))
  obtain ⟨_,x⟩ := tagExists i.1.1 j.1.1
  obtain ⟨_,y⟩ := tagExists k.1.1 m.1.1
  obtain ⟨_,v⟩ := tagExists x.ord y.ord
  obtain ⟨_,u⟩ := tagExists (u:=d) (fun _ hi => memberOrd o hi) v.ord
  exact ⟨_,u.ord,⟨_,_,_,_,_,_,_,i,j,k,m,x,y,v,u⟩,
    keptTag (ordinalOD w w o) (keptTag (keptTag oi oj x) (keptTag ok om y) v) u⟩

end IU611.Fusion
