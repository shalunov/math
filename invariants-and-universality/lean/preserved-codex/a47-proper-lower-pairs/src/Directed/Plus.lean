import Directed.Negative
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

theorem selected (a : Inside r₀) (b : Inside x₀) (g : Arithmetic M) (B : Real M) (j l : N M) :
    let r := cp j (ask (seedOf g B r₀ x₀) j)
    let k := cell r l
    translate g B r₀ x₀ k = g.mul (cp k (cp 1 (cp (r₀ k) (x₀ k)))) := by
  let z := ask (seedOf g B r₀ x₀) j
  let k := cell (cp j z) l
  have t : switch g.project B k (past r₀ x₀ k) = 1 :=
    (switch_main g.projectPC a b B j z l (ask_le _ _)).trans (ite_eq_left rfl)
  change route _ _ _ (cp k (cp (past r₀ x₀ k) _)) = _
  rw [route_at,t]

theorem plus_row {prime : Fn M} (c : Cyclic g prime)
    (a : Inside r₀) (b : Inside x₀) (l : Range g r₀) (m : Range g x₀)
    (B : Real M) (j : N M) :
    let r := cp j (ask (seedOf g B r₀ x₀) j)
    PlusRow (prime r) (cyclic (name g.project x₀) r) (cyclic (output g B r₀ x₀) r)
      (cyclic (name g.project r₀) r) (code (negRow g prime r r₀)) := by
  intro r n
  let k := cell r n
  have p : hi r ≤ 1 := by rw [show r = _ from rfl,hi_cp]; exact ask_le _ _
  have u := c.limit r n _ p (l k)
  have v := c.limit r n _ p (m k)
  have w := c.limit r n _ p (translate_range B l m k)
  have h := (negPC g prime r (Computes.self a)).1
  have e : translate g B r₀ x₀ k = _ := selected a b g B j n
  refine ⟨_,_,_,_,v,w,u,(minus_spec u).1,cyclic_at g.projectPC b p n,
    cyclic_at g.projectPC (translated_in g B a b) p n,cyclic_at g.projectPC a p n,
    graphAt h n,?_,(minus_spec u).2⟩
  rw [e]
  exact c.law r n _ _ p (l k) (m k)

/-- A sample is a reversible bit conversion at a single tape. -/
def Encoding (g : Arithmetic M) (d : Design M) (R : Real M) (x : Fn M) :=
  Inside x ∧ Range g x ∧
  Finite.Implements R d.bits (bit (name g.project x)) ∧
  Finite.Implements (name g.project x) d.unroll (bit R)

/-- Program specifications on arguments in range. The sample program
reads just R, not B or the independent input. -/
structure Programs (g : Arithmetic M) (d : Design M) : Prop where
  mult : ∀ B r x, Inside r → Inside x → Range g r → Range g x →
    Finite.Implements (seedOf g B r x).tuple d.main (bit (output g B r x))
  neg : ∀ R r, Encoding g d R r → ∀ k, hi k ≤ 1 →
    Finite.Implements R (d.sampler k) (bit (code (negRow g d.prime k r)))

theorem alphabet (c : Cyclic g D₀.prime) (f : Programs g D₀) (e : Encoding g D₀ R r₀)
    (q : ∀ Z, MartinLof (join B R) Z → ∃ x, Encoding g D₀ Z x) :
    D₀.Alphabet B R := by
  intro Z u
  obtain ⟨x,h,b,v,_⟩ := q Z u
  obtain ⟨a,l,p,t⟩ := e
  have eq : D₀.seed B R Z = seedOf g B r₀ x := by
    unfold Design.seed
    rw [Program.readout_exact p,Program.readout_exact v];rfl
  let s := seedOf g B r₀ x
  have y := f.mult B _ _ a h l b
  have right : D₀.right s = output g B r₀ x := Program.readout_exact y
  have root : D₀.root s = R := Program.readout_exact t
  dsimp only
  rw [eq]
  refine ⟨chart a h l b right,?_,root,?_⟩
  · change D₀.Valid s
    rw [Design.Valid,root,right]
    exact ⟨t,p,y⟩
  intro n
  let r := cp n (ask s n)
  have j : hi r ≤ 1 := by unfold r;rw [hi_cp];exact ask_le _ _
  have k := f.neg _ _ ⟨a,l,p,t⟩ r j
  change Finite.Implements (D₀.root s) (D₀.sampler r)
    (bit (Program.readout (D₀.root s) (D₀.sampler r))) ∧
    PlusRow _ (cyclic s.chart r) (cyclic (D₀.right s) r) (cyclic s.label r)
    (Program.readout (D₀.root s) (D₀.sampler r))
  rw [root,right,Program.readout_exact k]
  exact ⟨k,plus_row c a h l b B n⟩

end Product

end Directed
