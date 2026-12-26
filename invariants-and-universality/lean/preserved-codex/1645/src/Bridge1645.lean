import NamedGroup1645

/-! Finite observations transferred from ordinary groups to canonical
names. The ultrafilters in these observations are over the same B. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631 IU1632 History
universe u
variable {B D X I : Type u} [CompleteBooleanAlgebra B] [Group X] {a κ : Cardinal.{u}}

abbrev Src (B : Type u) [CompleteBooleanAlgebra B] (a : Cardinal.{u}) (X : Type u) :=
  Row (Ultra B) a X

structure Bridge (c : Palette B D X κ) (x : Src B a X) (F : (I → X) → X) where
  y : Color a → D → X
  mem : ∀ i, c.covered (y i)
  eq : ∀ (p : B) i j, (∀ U : Ultra B, U.holds p ↔ x U i = x U j) → c.v.eqv (y i) (y j) = p
  one : ∀ (p : B) i, (∀ U : Ultra B, U.holds p → x U i = 1) → p ≤ c.v.eqv (y i) 1
  mul : ∀ (p : B) i j k, (∀ U : Ultra B, U.holds p → x U i = x U j * x U k) →
    p ≤ c.v.eqv (y i) (y j * y k)
  op : ∀ (p : B) i (u : I → Color a),
    (∀ U : Ultra B, U.holds p → x U i = F fun j => x U (u j)) →
      p ≤ c.v.eqv (y i) (fun d => F fun j => y (u j) d)

structure Rich (c : Palette B D X κ) (a : Cardinal.{u}) (F : (I → X) → X) : Prop where
  closed : c.Closed
  op : ∀ u : I → Color κ, ∃ j, (fun d => F fun i => c.rep (u i) d) = c.rep j
  rows : ∀ x : Src B a X, Nonempty (Bridge c x F)

namespace Bridge
variable {c : Palette B D X κ} {x : Src B a X} {F : (I → X) → X} (b : Bridge c x F)

def send (slot : Color a → Color a) (z : Val B a) : Val B κ :=
  z.mix fun i => c.encode (b.y (slot i))

theorem atPiece (slot : Color a → Color a) {p : B} {z : Val B a} {i : Color a}
    (hz : p ≤ z.piece i) : c.Track p (b.send slot z) (b.y (slot i)) := by
  have h := hz.trans (z.mix_at (fun j => c.encode (b.y (slot j))) i)
  exact ⟨c.ext (c.encoded (b.mem _)).mem (h.trans_eq (Index.agree_symm _ _)),
    c.v.trans (h.trans (c.decode_congr _ _)) (c.decoded (b.mem _))⟩

end Bridge
end IU1645
end
#print axioms IU1645.Bridge.atPiece
