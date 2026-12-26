import ICDef

open FirstOrder FirstOrder.Language
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

macro "internal_def" : tactic =>
  `(tactic| (first | unfold D₁ | unfold D₂ | skip
             repeat' first | apply Coord.arg | apply Coord.par | apply D.mem | apply D.eq |
               apply D.and | apply D.or | apply D.iff | apply D.not | apply D.imp |
               apply D.all | apply D.ex))

theorem D.pre {α β : Type} {P : (α → V) → Prop} (d : D P) (f : α → β) :
    D (fun v : β → V => P (v ∘ f)) := by
  obtain ⟨n,a,φ,hφ⟩ := d
  refine ⟨n,a,φ.relabel (Sum.map f id),fun v => ?_⟩
  have eq : Sum.elim v a ∘ Sum.map f id = Sum.elim (v ∘ f) a := by
    funext i; cases i <;> rfl
  rw [Formula.realize_relabel,eq]
  exact hφ _

theorem D₂.atArgs {α : Type} {P : V → V → Prop} (d : D₂ P) (i j : α) :
    D (fun v : α → V => P (v i) (v j)) :=
  D.pre (P := fun v : Bool → V => P (v true) (v false)) d
    (fun b => if b then i else j)

theorem D₁.atArg {α : Type} {P : V → Prop} (d : D₁ P) (i : α) :
    D (fun v : α → V => P (v i)) :=
  D.pre (P := fun v : Bool → V => P (v true)) d (fun _ => i)

theorem sub.refl (a : V) : sub a a := fun _ h => h
theorem sub.trans (f : sub a b) (g : sub b c) : sub a c := fun i h => g i (f i h)

theorem fn.unique {f : V} {A B : V → Prop} (h : fn f A B)
    (u : G f x a) (v : G f x b) (hx : A x) : a = b := (h.2 x hx).unique u v

namespace ZF
variable (h : ZF z w)
include h

theorem empty (x : V) : ¬e x z := h.1 x
theorem zero : N w z := h.2.1.1
theorem next (hx : N w x) : ∃ y, N w y ∧ succ x y := h.2.1.2 x hx
theorem antisymm (p : sub x y) (q : sub y x) : x = y := h.2.2.2.1 x y p q
theorem ext (f : ∀ t, e t x ↔ e t y) : x = y :=
  h.antisymm (fun i => (f i).mp) (fun i => (f i).mpr)
theorem uniqueSucc (p : succ x y) (q : succ x a) : y = a :=
  h.ext fun t => (p t).trans (q t).symm
theorem nextMem (hx : N w x) (f : succ x y) : N w y := by
  obtain ⟨j,nj,q⟩ := h.next hx
  exact h.uniqueSucc q f ▸ nj

theorem pair (x y : V) : ∃ p, up x y p := h.2.2.2.2.1 x y
theorem sUnion (a : V) : ∃ u, ∀ x, e x u ↔ ∃ b, e b a ∧ e x b := h.2.2.2.2.2.1 a
theorem pow (a : V) : ∃ p, ∀ x, e x p ↔ sub x a := h.2.2.2.2.2.2.1 a
theorem regular (ne : x ≠ z) : ∃ a, e a x ∧ ∀ b, e b a → ¬e b x :=
  h.2.2.2.2.2.2.2.1 x ne

theorem inhabited (ne : a ≠ z) : ∃ t, e t a := by
  obtain ⟨x,hx,_⟩ := h.regular ne
  exact ⟨x,hx⟩

theorem neZero (hx : e x a) : a ≠ z := fun eq => h.empty x (eq ▸ hx)
theorem irreflexive (x : V) : ¬ e x x := by
  obtain ⟨p,hp⟩ := h.pair x x
  have xp := (hp x).mpr (.inl rfl)
  obtain ⟨a,ha,f⟩ := h.regular (h.neZero xp)
  have e' := (hp a).mp ha
  have r : a = x := e'.elim id id
  subst a
  exact fun e => f x e xp

theorem union (a b : V) : ∃ u, ∀ x, e x u ↔ e x a ∨ e x b := by
  obtain ⟨p,hp⟩ := h.pair a b
  obtain ⟨u,hu⟩ := h.sUnion p
  refine ⟨u, fun x => (hu x).trans ?_⟩
  constructor
  · rintro ⟨v,hv,hx⟩
    rcases (hp v).mp hv with rfl | rfl
    · exact .inl hx
    · exact .inr hx
  · exact Or.rec (fun ha => ⟨a,(hp _).mpr (.inl rfl),ha⟩)
      (fun hb => ⟨b,(hp _).mpr (.inr rfl),hb⟩)

theorem opExists (a b : V) : ∃ p, op a b p := by
  obtain ⟨x,hx⟩ := h.pair a a
  obtain ⟨y,hy⟩ := h.pair a b
  obtain ⟨p,hp⟩ := h.pair x y
  exact ⟨p,x,y,hx,hy,hp⟩

theorem productBound (a b : V) :
    ∃ p, ∀ x y v, e x a → e y b → op x y v → e v p := by
  obtain ⟨u,hu⟩ := h.union a b
  obtain ⟨r,hr⟩ := h.pow u
  obtain ⟨p,hp⟩ := h.pow r
  refine ⟨p,?_⟩
  rintro x y v hx hy ⟨s,t,hs,ht,hv⟩
  apply (hp _).mpr
  intro k hk
  apply (hr _).mpr
  intro l hl
  apply (hu _).mpr
  rcases (hv _).mp hk with rfl | rfl
  · have el := (hs _).mp hl
    exact .inl ((el.elim id id).symm ▸ hx)
  · exact ((ht _).mp hl).elim (fun eq => .inl (eq.symm ▸ hx)) (fun eq => .inr (eq.symm ▸ hy))

omit h in
theorem opUnique {v : V} (p : op x y v) (q : op a b v) : x = a ∧ y = b := by
  obtain ⟨s,t,hs,ht,hv⟩ := p
  obtain ⟨u,r,hu,hr,hv'⟩ := q
  have first : x = a := by
    have eu := (hv u).mp ((hv' u).mpr (.inl rfl))
    have xu : e x u := eu.elim (fun q => q.symm ▸ (hs _).mpr (.inl rfl))
      (fun q => q.symm ▸ (ht _).mpr (.inl rfl))
    exact ((hu x).mp xu).elim id id
  refine ⟨first,?_⟩
  subst a
  have bxy : b = x ∨ b = y := by
    have hh := (hr b).mpr (.inr rfl)
    rcases (hv r).mp ((hv' r).mpr (.inr rfl)) with rfl | rfl
    · exact .inl (((hs _).mp hh).elim id id)
    · exact (ht _).mp hh
  have yxb : y = x ∨ y = b := by
    have hh := (ht y).mpr (.inr rfl)
    rcases (hv' t).mp ((hv t).mpr (.inr rfl)) with rfl | rfl
    · exact .inl (((hu _).mp hh).elim id id)
    · exact (hr _).mp hh
  exact yxb.elim (fun yx => bxy.elim (fun bx => yx.trans bx.symm) Eq.symm) id

theorem relSet (a b : V) (P : V → V → Prop) (d : D₂ P) :
    ∃ g, rel g (fun x => e x a) (fun y => e y b) ∧
      ∀ x y, G g x y ↔ e x a ∧ e y b ∧ P x y := by
  have : Nonempty V := ⟨a⟩
  obtain ⟨p,hp⟩ := h.productBound a b
  have d' : D₁ (fun v => ∃ x y, e x a ∧ e y b ∧ P x y ∧ op x y v) := by
    unfold D₁
    apply D.ex
    apply D.ex
    apply D.and
    · internal_def
    apply D.and
    · internal_def
    apply D.and
    · exact d.atArgs (α := (Bool ⊕ Unit) ⊕ Unit) (.inl (.inr ())) (.inr ())
    internal_def
  obtain ⟨g,hg⟩ := h.sep p _ d'
  refine ⟨g,?_,?_⟩
  · intro t ht
    obtain ⟨x,y,hx,hy,_,o⟩ := ((hg t).mp ht).2
    exact ⟨x,y,hx,hy,o⟩
  · intro x y
    constructor
    · rintro ⟨v,hv,o⟩
      obtain ⟨x',y',hx',hy',p',o'⟩ := ((hg v).mp hv).2
      obtain ⟨rfl,rfl⟩ := opUnique o o'
      exact ⟨hx',hy',p'⟩
    · rintro ⟨hx,hy,hp'⟩
      obtain ⟨t,o⟩ := h.opExists x y
      exact ⟨t,(hg _).mpr ⟨hp _ _ _ hx hy o,x,y,hx,hy,hp',o⟩,o⟩

theorem graph (a b : V) (P : V → V → Prop) (d : D₂ P)
    (f : ∀ x, e x a → ∃! y, e y b ∧ P x y) :
    ∃ g, fn g (fun x => e x a) (fun y => e y b) ∧
      ∀ x y, G g x y ↔ e x a ∧ e y b ∧ P x y := by
  obtain ⟨g,r,gp⟩ := h.relSet a b P d
  refine ⟨g,⟨r,fun x hx => ?_⟩,gp⟩
  simpa only [gp,hx,true_and] using f x hx

end ZF

theorem rel.typed {X Y : V → Prop} {f : V} (h : rel f X Y) (hx : G f x y) :
    X x ∧ Y y := by
  obtain ⟨p,hp,o⟩ := hx
  obtain ⟨x',y',a',b',o'⟩ := h p hp
  obtain ⟨rfl,rfl⟩ := ZF.opUnique o o'
  exact ⟨a',b'⟩

theorem fn.typed {X Y : V → Prop} {f : V} (h : fn f X Y) (hx : G f x y) :
    X x ∧ Y y := h.1.typed hx

theorem fn.val {X Y : V → Prop} {f : V} (h : fn f X Y) (hx : X x) :
    ∃ y, G f x y := (h.2 x hx).exists

end IU842
