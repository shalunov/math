import GroupTuple1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Normalize
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Rl J L W Y : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}

def slot (V : S.{u}) : List Bool → S.{u} → S.{u} → Prop
  | [], t, a => t.Equiv a
  | b :: s, t, a => ∃ l ∈ V, ∃ r ∈ V, t.Equiv (pairSet l r) ∧ slot V s (if b then r else l) a

theorem slotD (c : Frame V m) (s : List Bool) : Relation c (slot V s) := by
  induction s with
  | nil => exact fun a b => a.eq b
  | cons b s ih =>
    intro A R x y a d
    cases b
    · exact ((a.wk.wk.eq ((var c).wk.pair (var c))).and
        (ih (var c).wk d.wk.wk)).existsV.existsV
    · exact ((a.wk.wk.eq ((var c).wk.pair (var c))).and
        (ih (var c) d.wk.wk)).existsV.existsV

theorem slotEq (s : List Bool) {t u a : S.{u}} (e : t.Equiv u) :
    slot V s t a ↔ slot V s u a := by
  cases s with
  | nil => exact ⟨fun p => e.symm.trans p,fun p => e.trans p⟩
  | cons b s =>
    exact ⟨fun ⟨l,hl,r,hr,p,q⟩ => ⟨l,hl,r,hr,e.symm.trans p,q⟩,
      fun ⟨l,hl,r,hr,p,q⟩ => ⟨l,hl,r,hr,e.trans p,q⟩⟩

theorem project (s : List Bool) {l r : S.{u}} (hl : l ∈ V) (hr : r ∈ V)
    (b : Bool) (a : S.{u}) :
    slot V (b::s) (pairSet l r) a ↔ slot V s (if b then r else l) a := by
  constructor
  · rintro ⟨l',_,r',_,e,p⟩
    obtain ⟨f,g⟩ := groundPair_inj e
    cases b
    · exact (slotEq s f).mpr p
    · exact (slotEq s g).mpr p
  exact fun p => ⟨l,hl,r,hr,.refl _,p⟩

def fieldAt (V L : S.{u}) (s : List Bool) (h a : S.{u}) :=
  ∃ t ∈ V, pairSet h t ∈ L ∧ slot V s t a

theorem fieldD (c : Frame V m) (hl : L ∈ V) (s : List Bool) :
    Relation c (fieldAt V L s) := fun x y =>
  (((con c hl).edge x.wk (var c)).and (slotD c s (var c) y.wk)).existsV

structure Entry (V K L Y h : S.{u}) (d : Row.{u}) : Prop where
  edge : pairSet h d.code ∈ L
  laws : d.Laws V K
  bounded : sub d.X Y

variable {h a : S.{u}} {d : Row.{u}}

theorem projections (c : Frame V m) (l : Listed V K J L W Y) (p : Entry V K L Y h d) :
    (∀ a, fieldAt V L [false,false] h a ↔ d.X.Equiv a) ∧
    (∀ a, fieldAt V L [false,true] h a ↔ d.e.Equiv a) ∧
    (∀ a, fieldAt V L [true,false,false] h a ↔ d.mul.Equiv a) ∧
    (∀ a, fieldAt V L [true,true,true,true] h a ↔ d.base.Equiv a) := by
  have f (s : List Bool) (a : S.{u}) : fieldAt V L s h a ↔ slot V s d.code a := by
    constructor
    · rintro ⟨t,_,ht,st⟩
      exact (slotEq s (unique l.fn ht p.edge)).mp st
    exact fun t => ⟨_,c.down l.codes (typed l.fn p.edge).2,p.edge,t⟩
  have g := p.laws
  have he := c.down g.carrier g.unit
  have x := c.pair g.carrier he
  have y := c.pair g.product g.inverse
  have z := c.pair g.indices g.basis
  have u := c.pair g.topology z
  have v := c.pair y u
  simp only [f,Row.code,project _ x v, Bool.false_eq_true, ↓reduceIte,project _ g.carrier he,
    project _ y u,project _ g.product g.inverse,project _ g.topology z,project _ g.indices g.basis]
  exact ⟨fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ => Iff.rfl⟩

end IU1795.Ordinary.Normalize
end
