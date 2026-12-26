import IU844Omega
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
set_option maxHeartbeats 4800000

/-- Uniform substitution of names into a binary predicate. -/
def Internal₂ (R : M → M → Prop) : Prop :=
  ∀ {α : Type} {x y : (α → M) → M}, TermD x → TermD y → PredD (fun v => R (x v) (y v))

def Internal₁ (P : M → Prop) : Prop :=
  ∀ {α : Type} {x : (α → M) → M}, TermD x → PredD (fun v => P (x v))

namespace FO
variable {α : Type} {s : (α → M) → M}

theorem lift₂ (h : TermD s) :
    TermD (fun v : (α ⊕ Unit) ⊕ Unit → M => s (drop (drop v))) :=
  lift (lift h)
theorem lift₃ (h : TermD s) :
    TermD (fun v : ((α ⊕ Unit) ⊕ Unit) ⊕ Unit → M => s (drop (drop (drop v)))) :=
  lift (lift₂ h)
theorem lift₄ (h : TermD s) :
    TermD (fun v : (((α ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit → M => s (drop (drop (drop (drop v))))) :=
  lift (lift₃ h)
theorem lift₅ (h : TermD s) :
    TermD (fun v : ((((α ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit → M =>
      s (drop (drop (drop (drop (drop v)))))) := lift (lift₄ h)
end FO

macro "in_step" : tactic => `(tactic|
  first
  | apply FO.app
  | apply FO.ordered
  | apply FO.pair
  | apply FO.lift₂
  | apply FO.lift₃
  | apply FO.lift₄
  | apply FO.lift₅
  | fol_step)
macro "inside" : tactic => `(tactic| repeat' in_step)

theorem Internal₂.diag {R : M → M → Prop} (d : Internal₂ R) :
    PredD (fun v : Fin 2 → M => R (v 0) (v 1)) :=
  d (FO.proj 0) (FO.proj 1)

theorem Internal₁.diag {P : M → Prop} (d : Internal₁ P) :
    PredD (fun v : Fin 1 → M => P (v 0)) := d (FO.proj 0)

namespace ZF
variable (zf : ZF M)
include zf

theorem collect (R : M → M → Prop) (a : M)
    (d : PredD (fun v : Fin 2 → M => R (v 0) (v 1)))
    (t : ∀ x, x ∈ᵐ a → ∃! y, R x y) :
    ∃ b, ∀ y, y ∈ᵐ b ↔ ∃ x, x ∈ᵐ a ∧ R x y :=
  zf.replacement {v | R v.1 v.2} d a t

theorem graphOf (R : M → M → Prop) (a : M) (d : Internal₂ R)
    (t : ∀ x, x ∈ᵐ a → ∃! y, R x y) :
    ∃ f, Graph f a ∧ ∀ x y, App f x y ↔ x ∈ᵐ a ∧ R x y := by
  let B := fun x p => ∃ y, R x y ∧ Ordered x y p
  have db : PredD (fun v : Fin 2 → M => B (v 0) (v 1)) := by
    unfold B
    repeat' first | apply d | in_step
  have tb : ∀ x, x ∈ᵐ a → ∃! p, B x p := by
    intro x hx
    obtain ⟨y,hy,huniq⟩ := t x hx
    obtain ⟨p,hp⟩ := zf.ordered x y
    refine ⟨p,⟨y,hy,hp⟩,?_⟩
    rintro q ⟨z,hz,ho⟩
    obtain rfl := huniq z hz
    exact zf.ordered_unique ho hp
  obtain ⟨f,hf⟩ := zf.collect B a db tb
  have hf' : ∀ x y, App f x y ↔ x ∈ᵐ a ∧ R x y := by
    intro x y
    constructor
    · rintro ⟨p,hp,hxy⟩
      obtain ⟨u,hu,v,hv,ho⟩ := (hf p).1 hp
      obtain ⟨rfl,rfl⟩ := hxy.inj ho
      exact ⟨hu,hv⟩
    · rintro ⟨hx,hy⟩
      obtain ⟨p,hp⟩ := zf.ordered x y
      exact ⟨p,(hf p).2 ⟨x,hx,y,hy,hp⟩,hp⟩
  refine ⟨f,⟨?_,?_⟩,hf'⟩
  · intro p hp
    obtain ⟨x,hx,y,_,hy⟩ := (hf p).1 hp
    exact ⟨x,y,hx,hy⟩
  · intro x hx
    obtain ⟨y,hy,hu⟩ := t x hx
    exact ⟨y,(hf' x y).2 ⟨hx,hy⟩,fun z hz => hu z ((hf' x z).1 hz).2⟩

theorem boundedGraph (R : M → M → Prop) (a b : M) (d : Internal₂ R) :
    ∃ f, Graph f a ∧ ∀ x, x ∈ᵐ a → ∀ y, App f x y ↔
      ∀ z, z ∈ᵐ y ↔ z ∈ᵐ b ∧ R x z := by
  let T := fun x y => ∀ z, z ∈ᵐ y ↔ z ∈ᵐ b ∧ R x z
  have dt : Internal₂ T := by
    intro α x y hx hy
    unfold T
    repeat' first | apply d | in_step
  have tt : ∀ x, x ∈ᵐ a → ∃! y, T x y := by
    intro x _
    have dx : PredD (fun v : Fin 1 → M => R x (v 0)) := d (FO.const _) (FO.proj _)
    obtain ⟨y,hy⟩ := zf.sep _ b dx
    exact ⟨y,hy,fun u hu => zf.ext u y fun z => (hu z).trans (hy z).symm⟩
  obtain ⟨f,hf,hr⟩ := zf.graphOf T a dt tt
  exact ⟨f,hf,fun x hx y => (hr x y).trans (and_iff_right hx)⟩

theorem union₂ (x y : M) : ∃ s, Union x y s := by
  obtain ⟨p,hp⟩ := zf.pairing x y
  obtain ⟨s,hs⟩ := zf.union p
  refine ⟨s, fun z => (hs z).trans ⟨?_,?_⟩⟩
  · rintro ⟨t,ht,hz⟩
    rcases (hp t).1 ht with rfl|rfl
    · exact .inl hz
    · exact .inr hz
  · exact fun h => h.elim (fun k => ⟨x,hp.left,k⟩) (fun k => ⟨y,hp.right,k⟩)

theorem product (x y : M) : ∃ P, Product x y P := by
  obtain ⟨u,hu⟩ := zf.union₂ x y
  obtain ⟨p,hp⟩ := zf.power u
  obtain ⟨s,hs⟩ := zf.power p
  let R := fun t => ∃ a b, a ∈ᵐ x ∧ b ∈ᵐ y ∧ Ordered a b t
  have d : PredD (fun v : Fin 1 → M => R (v 0)) := by
    unfold R
    inside
  obtain ⟨q,hq⟩ := zf.sep R s d
  refine ⟨q,fun t => (hq t).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨a,b,ha,hb,r,v,hr,hv,ht⟩ := h
  have au := (hu a).2 (.inl ha)
  have bu := (hu b).2 (.inr hb)
  apply (hs t).2
  intro e he
  apply (hp e).2
  intro i hi
  rcases (ht e).1 he with rfl|rfl
  · rcases (hr i).1 hi with rfl|rfl <;> exact au
  · rcases (hv i).1 hi with rfl|rfl
    · exact au
    · exact bu

theorem graph_ext {a f g : M} (hf : Graph f a) (hg : Graph g a)
    (h : ∀ x, x ∈ᵐ a → ∀ y, App f x y ↔ App g x y) : f = g := by
  refine zf.ext f g fun p => ⟨fun hp => ?_,fun hp => ?_⟩
  · obtain ⟨x,y,hx,ho⟩ := hf.1 p hp
    obtain ⟨t,ht,hoe⟩ := (h x hx y).1 ⟨p,hp,ho⟩
    exact zf.ordered_unique hoe ho ▸ ht
  · obtain ⟨x,y,hx,ho⟩ := hg.1 p hp
    obtain ⟨t,ht,hoe⟩ := (h x hx y).2 ⟨p,hp,ho⟩
    exact zf.ordered_unique hoe ho ▸ ht

theorem restrict {a b f : M} (hf : Graph f a) (h : Sub b a) :
    ∃ g, Graph g b ∧ PrefixEq g f b := by
  have d : Internal₂ (App f) := fun hx hy => FO.app (FO.const _) hx hy
  obtain ⟨g,hg,r⟩ := zf.graphOf (App f) b d fun x hx => hf.2 x (h x hx)
  exact ⟨g,hg,fun i hi y => (r i y).trans (and_iff_right hi)⟩

end ZF
end IU844
