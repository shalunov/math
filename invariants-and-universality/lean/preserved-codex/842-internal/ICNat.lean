import ICSets

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {f g i j k l : V}

theorem D.unique {α : Type} {R : (α → V) → V → Prop}
    (h : D (fun v => ∃ x, R v x ∧ ∀ y, R v y → y = x)) :
    D (fun v => ∃! x, R v x) := h

macro "fm" : tactic =>
  `(tactic| (first | unfold D₁ | unfold D₂ | skip
             repeat' first | apply Coord.arg | apply Coord.par | apply D.mem | apply D.eq |
               apply D.and | apply D.or | apply D.iff | apply D.not | apply D.imp |
               apply D.all | apply D.ex | apply D.unique))

namespace ZF
variable (h : ZF z w)
include h

theorem upSingle {p q : V} (d : up a b p) (g : up a b q) : p = q :=
  h.ext fun t => (d t).trans (g t).symm

theorem opSingle {p q : V} (d : op a b p) (g : op a b q) : p = q := by
  obtain ⟨s,t,hs,ht,hp⟩ := d
  obtain ⟨u,v,hu,hv,hq⟩ := g
  rw [h.upSingle hs hu,h.upSingle ht hv] at hp
  exact h.upSingle hp hq

theorem relSub {X Y : V → Prop} (hf : rel f X Y) (ha : ∀ x y, G f x y → G g x y) :
    sub f g := by
  intro p hp
  obtain ⟨a,b,_,_,o⟩ := hf p hp
  obtain ⟨r,hr,o'⟩ := ha a b ⟨p,hp,o⟩
  exact h.opSingle o' o ▸ hr

theorem fnExt {X Y Z : V → Prop} (hf : fn f X Y) (hg : fn g X Z)
    (agree : ∀ x y, G f x y → G g x y) : f = g := by
  refine h.antisymm (h.relSub hf.1 agree) (h.relSub hg.1 ?_)
  intro x y ha
  have hx := (hg.typed ha).1
  obtain ⟨b,hb⟩ := hf.val hx
  exact hg.unique (agree _ _ hb) ha hx ▸ hb

theorem natSub (ni : N w i) : sub i w := by
  have : Nonempty V := ⟨z⟩
  refine h.induct (fun i => sub i w) (by fm) (fun x h' => (h.empty x h').elim) ?_ _ ni
  intro a b na hab p x xb
  exact ((hab x).mp xb).elim (p x) (fun eq => eq.symm ▸ na)

theorem transNat (ni : N w i) : ∀ a, e a i → sub a i := by
  have : Nonempty V := ⟨z⟩
  refine h.induct (fun i => ∀ a, e a i → sub a i) (by fm)
    (fun x h' => (h.empty x h').elim) ?_ _ ni
  intro a b _ hab p x xb y hy
  apply (hab y).mpr
  left
  rcases (hab x).mp xb with xa | rfl
  · exact p x xa y hy
  · exact hy

theorem pred (ni : N w i) : i = z ∨ ∃ j, N w j ∧ succ j i := by
  have : Nonempty V := ⟨z⟩
  exact h.induct (fun t => t = z ∨ ∃ j, N w j ∧ succ j t) (by fm)
    (.inl rfl) (fun a _ na hab _ => .inr ⟨a,na,hab⟩) _ ni

theorem zeroLe (ni : N w i) : e z i ∨ i = z := by
  have : Nonempty V := ⟨z⟩
  exact h.induct (fun i => e z i ∨ i = z) (by fm) (.inr rfl)
    (fun _ _ _ s t => .inl ((s z).mpr (t.imp_right Eq.symm))) _ ni

theorem succLe (nj : N w j) (a : succ i k) (ij : e i j) : e k j ∨ k = j := by
  have : Nonempty V := ⟨z⟩
  refine h.induct (fun b => e i b → e k b ∨ k = b) (by fm)
    (fun t => (h.empty _ t).elim) ?_ _ nj ij
  intro x y _ s p iy
  rcases (s i).mp iy with ix | rfl
  · exact .inl ((s k).mpr (p ix))
  · exact .inr (h.uniqueSucc a s)

theorem tri (ni : N w i) (nj : N w j) : e i j ∨ i = j ∨ e j i := by
  have : Nonempty V := ⟨z⟩
  refine h.induct (fun t => e t j ∨ t = j ∨ e j t) (by fm) ?_ ?_ _ ni
  · exact (h.zeroLe nj).elim Or.inl (fun e => .inr (.inl e.symm))
  · intro x y _ s p
    rcases p with hlt|rfl|hgt
    · exact (h.succLe nj s hlt).elim Or.inl (fun e => .inr (.inl e))
    · exact .inr (.inr ((s _).mpr (.inr rfl)))
    · exact .inr (.inr ((s _).mpr (.inl hgt)))

theorem subsetLeast (P : V → Prop) (d : D₁ P) (ex : ∃ i, N w i ∧ P i) :
    ∃ i, N w i ∧ P i ∧ ∀ j, e j i → ¬ P j := by
  obtain ⟨a,ha⟩ := h.sep w P d
  obtain ⟨i,ni,pi⟩ := ex
  obtain ⟨x,hx,m⟩ := h.regular (h.neZero ((ha i).mpr ⟨ni,pi⟩))
  obtain ⟨nx,px⟩ := (ha x).mp hx
  exact ⟨x,nx,px,fun j jx pj => m j jx ((ha j).mpr ⟨h.natSub nx j jx,pj⟩)⟩

theorem product (a b : V) : ∃ p, ∀ x, e x p ↔ box a b x := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨r,hr⟩ := h.productBound a b
  obtain ⟨p,hp⟩ := h.sep r (box a b) (by fm)
  refine ⟨p,fun x => (hp x).trans (and_iff_right_of_imp ?_)⟩
  exact fun ⟨i,j,hi,hj,o⟩ => hr i j x hi hj o

theorem seqSet : ∃ B, ∀ x, e x B ↔ play w x := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨p,hp⟩ := h.product w w
  obtain ⟨s,hs⟩ := h.pow p
  obtain ⟨B,hB⟩ := h.sep s (play w) (by fm)
  refine ⟨B,fun x => (hB x).trans (and_iff_right_of_imp ?_)⟩
  intro px
  exact (hs x).mpr fun a ha => (hp a).mpr (px.1 a ha)

theorem restrictSeq (f : V) (pf : play w f) (ni : N w i) :
    ∃! a, seq w i a ∧ sub a f := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨g,hg,spec⟩ := h.graph i w (G f) (by fm) (by
    intro j hj
    obtain ⟨u,hu⟩ := fn.val pf (h.natSub ni j hj)
    exact ⟨u,⟨(fn.typed pf hu).2,hu⟩,fun _ u' => fn.unique pf u'.2 hu (h.natSub ni j hj)⟩)
  refine ⟨g,⟨hg,h.relSub hg.1 fun x y r => ((spec x y).mp r).2.2⟩,?_⟩
  rintro a ⟨pa,s⟩
  refine h.fnExt pa hg ?_
  intro j b r
  obtain ⟨t,ht,o⟩ := r
  have ha := fn.typed pa (x := j) (y := b) ⟨t,ht,o⟩
  exact (spec j b).mpr ⟨ha.1,ha.2,t,s _ ht,o⟩

end ZF
end IU842
