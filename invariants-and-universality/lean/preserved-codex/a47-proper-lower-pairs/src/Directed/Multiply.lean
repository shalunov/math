import Directed.Choice
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

def Range (g : Arithmetic M) (x : Fn M) := ∀ k, x k < g.size k

def translate (g : Arithmetic M) (B : Real M) (r x : Fn M) (k : N M) :=
  (tables g B).product (cp k (cp (past r x k) (cp (r k) (x k))))

theorem translated_in (g : Arithmetic M) (B : Real M) (a : Inside r₀) (b : Inside x₀) :
    Inside (translate g B r₀ x₀) :=
  let t := Num.norm (V.root M)
  let v := FnV.fixed (pairedInside a b)
  graph_exists ((FnV.fixed (tables g B).productPC.1).call (t.cp ((t.tab v).cp (v.call t))))

theorem translatePC (c : TLe B X) (a : Computes (bit X) r₀) (b : Computes (bit X) x₀) :
    Computes (bit X) (translate g B r₀ x₀) :=
  let u := a.pair b
  let v := ident.tab (r:=fun _ => fun k => cp (r₀ k) (x₀ k)) (u.ap ident.right)
  (Computes.trans c (tables g B).productPC).ap (ident.pair (v.pair u))

theorem translate_range (B : Real M) (l : Range g r₀) (m : Range g x₀) :
    Range g (translate g B r₀ x₀) :=
  fun k => (tables g B).bounded _ _ _ _ (l k) (m k)

theorem spin_range (R : Real M) (i : N M) (m : Range g x₀) : Range g (spin R i x₀) := by
  intro k
  unfold spin
  split
  · exact m k
  next h =>
    obtain ⟨y,p⟩ := g.even k h
    rw [p]
    exact twist_range _ (p ▸ m k)

def seedOf (g : Arithmetic M) (B : Real M) (r x : Fn M) := triple g.project B r x

def output (g : Arithmetic M) (B : Real M) (r x : Fn M) :=
  name g.project (translate g B r x)

theorem output_le (g : Arithmetic M) (B : Real M) (a : Inside r₀) (b : Inside x₀) :
    TLe (output g B r₀ x₀) (seedOf g B r₀ x₀).tuple :=
  let e := g.projectPC
  let y := join_r B (join (name g.project r₀) (name g.project x₀))
  namePC e (translatePC (join_l _ _) (Computes.trans ((join_l _ _).trans y) (enter e a))
    (Computes.trans ((join_r _ _).trans y) (enter e b)))

/-- Assemble the actual Chart from its binary representations. -/
theorem chart (a : Inside r₀) (b : Inside x₀) (l : Range g r₀) (m : Range g x₀)
    (t : D₀.right (seedOf g B r₀ x₀) = output g B r₀ x₀) :
    Nonempty (D₀.Chart (seedOf g B r₀ x₀)) := by
  let e := g.projectPC
  let y := translate g B r₀ x₀
  have u := translated_in g B a b
  let R := name g.project r₀
  have conf : ∀ W, W = name g.project y →
      ∃ z : Digits W, ∃ p : ∀ j, Digits (perm R W j),
        z.value = y ∧ ∀ j, (p j).value = spin R j y := by
    rintro _ rfl
    exact ⟨digits e u,presentation e u R,rfl,fun _ => rfl⟩
  obtain ⟨z,p,v,w⟩ := conf _ t
  refine ⟨⟨tables g B,digits e a,digits e b,z,presentation e b R,p,l,m,?_,?_,?_⟩⟩
  · intro k
    rw [v]; rfl
  · intro i k
    change spin R i x₀ k = react g.project _
    rw [react_at]
    exact turnAt_spin e a b i k x₀
  · intro i k
    rw [v,w i]
    change spin R i y k = react g.project _
    rw [react_at]
    exact turnAt_spin e a b i k y

end Product

end Directed
