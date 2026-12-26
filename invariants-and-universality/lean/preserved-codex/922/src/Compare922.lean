import Classes922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

namespace Numerical

open JPCube.Effective (Ar Fn RealVar)
open Computable

abbrev Node := ℕ × S

section Compare
variable {R : Node → Node → Prop} {a b c : Node}

def cmp (R : Node → Node → Prop) (a b : Node) :=
  ∃ G : Node × Node → Prop, G (a,b) ∧ ∀ p q, G (p,q) →
    ∀ u, R u p → ∃ v, R v q ∧ G (u,v)

def shorter (R : Node → Node → Prop) (a b : Node) := ∃ u, R u b ∧ cmp R a u

theorem cmp.match_child (h : cmp R a b) {u} (g : R u a) : ∃ v, R v b ∧ cmp R u v := by
  obtain ⟨G,e,r⟩ := h
  obtain ⟨v,c,t⟩ := r _ _ e _ g
  exact ⟨v,c,G,t,r⟩

theorem cmp_of (h : ∀ u, R u a → ∃ v, R v b ∧ cmp R u v) : cmp R a b := by
  refine ⟨fun p => p = (a,b) ∨ cmp R p.1 p.2,.inl rfl,?_⟩
  rintro p q (e|e) u g
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨v,t,f⟩ := h u g
    exact ⟨v,t,.inr f⟩
  obtain ⟨v,t,f⟩ := cmp.match_child e g
  exact ⟨v,t,.inr f⟩

theorem cmp.refl (R : Node → Node → Prop) (a : Node) : cmp R a a :=
  ⟨fun p => p.1 = p.2,rfl,fun a b e u h => ⟨u,(show a = b from e) ▸ h,rfl⟩⟩

theorem cmp.trans (h : cmp R a b) (k : cmp R b c) : cmp R a c := by
  refine ⟨fun p => ∃ d, cmp R p.1 d ∧ cmp R d p.2,⟨b,h,k⟩,?_⟩
  rintro p q ⟨d,e,f⟩ u g
  obtain ⟨v,t,i⟩ := cmp.match_child e g
  obtain ⟨w,j,l⟩ := f.match_child t
  exact ⟨w,j,v,i,l⟩

theorem cmp.acc (h : cmp R a b) (g : Acc R b) : Acc R a := by
  induction g generalizing a with
  | intro b _ ih =>
    apply Acc.intro
    intro u hu
    obtain ⟨v,hv,h⟩ := h.match_child hu
    exact ih v hv h

theorem cmp.short (h : cmp R a b) (g : shorter R b c) : shorter R a c := by
  obtain ⟨v,t,i⟩ := g
  exact ⟨v,t,h.trans i⟩

theorem shorter.weak (h : shorter R a b) (g : cmp R b c) : shorter R a c := by
  obtain ⟨v,t,i⟩ := h
  obtain ⟨w,j,l⟩ := g.match_child t
  exact ⟨w,j,i.trans l⟩

theorem shorter.le (h : shorter R a b) : cmp R a b := by
  refine ⟨fun p => shorter R p.1 p.2,h,?_⟩
  rintro p q ⟨v,t,i⟩ u g
  exact ⟨v,t,i.match_child g⟩

theorem irref (h : Acc R a) : ¬ shorter R a a := by
  induction h with
  | intro a _ ih =>
    rintro ⟨v,t,i⟩
    exact ih _ t (i.match_child t)

theorem alternative (h : Acc R b) (g : ¬cmp R a b) : shorter R b a := by
  induction h generalizing a with
  | intro b _ ih =>
    have f := mt (cmp_of (R := R) (a := a) (b := b)) g
    push Not at f
    obtain ⟨u,e,r⟩ := f
    exact ⟨u,e,cmp_of (fun v hv => ih v hv (r v hv))⟩

theorem cmp.low (hr : ComputablePred (fun p : Node × Node => R p.1 p.2)) :
    Low (fun p : Node × Node => cmp R p.1 p.2) := by
  classical
  let L := fun (s : RealVar) (p : Node × Node) => s (Encodable.encode p)
  have hl : Ar L := Ar.read Computable.encode
  let P := fun s (x : Node × Node) => L s x ∧ ∀ p q, L s (p,q) →
    ∀ u, R u p → ∃ v, R v q ∧ L s (u,v)
  have hp : Ar P := by
    unfold P
    apply hl.conj
    apply Ar.all
    apply Ar.all
    apply (hl.sub ((snd.comp fst).pair snd)).imp
    apply Ar.all
    apply ((Ar.atom hr).sub (snd.pair (snd.comp (fst.comp fst)))).imp
    apply Ar.ex
    exact ((Ar.atom hr).sub (snd.pair (snd.comp (fst.comp fst)))).conj
      (hl.sub ((snd.comp fst).pair snd))
  refine ⟨P,hp,fun x => ?_⟩
  constructor
  · rintro ⟨G,t,f⟩
    let s : RealVar := fun i => G (TypicalConstantSelection.decodeD i)
    have e : L s = G := by funext p; simp only [L,s,TypicalConstantSelection.decodeD_encode]
    exact ⟨s,by unfold P; rw [e]; exact ⟨t,f⟩⟩
  exact fun ⟨s,g⟩ => ⟨L s,g⟩

theorem shorter.low (hr : ComputablePred (fun p : Node × Node => R p.1 p.2)) :
    Low (fun p : Node × Node => shorter R p.1 p.2) := by
  unfold shorter
  apply Low.ex
  exact ((Low.atom hr).sub (snd.pair (snd.comp fst))).and
    ((cmp.low hr).sub ((fst.comp fst).pair snd))

end Compare
end Numerical
end IU922
