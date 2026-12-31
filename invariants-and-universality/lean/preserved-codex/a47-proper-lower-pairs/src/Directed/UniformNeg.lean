import Directed.UniformMultiply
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

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

variable {h₀ p₀ a₀ b₀ c₀ : N M}

open RR.Internal.Cubical
open FirstJump.Scalar.Internal (NonDyadic random_nondyadic rankPC)

open IU8114.Finite RR.Internal.Representation
variable {p₁ q₁ l₁ : Fn M} {e₁ e₂ e₃ : N M}

variable {I : Type u} {t₀ : I → Real M} {u₁ v₁ w₁ z₁ : I → Fn M}
variable {Y₀ X₀ : I → Real M}

variable {P₁ Q₁ : I → N M → Prop}

def indexedNeg (g : Arithmetic M) (x : Fn M) (z : N M) : N M :=
  let k := lo (lo z)
  let h := hi (lo z)
  let p := g.project (cp k (x (cell k (lo (hi z)))))
  if minus h p = hi (hi z) then 1 else 0

open SI in
theorem neg_machine (g : Arithmetic M) (bits : N M) :
    ∃ e, ∀ R x, Inside x → Implements R bits (bit (name g.project x)) →
      Implements R e (indexedNeg g x) := by
  let Ω := {p : Real M × Fn M // Inside p.2 ∧ Implements p.1 bits (bit (name g.project p.2))}
  let T := fun x : Ω => x.val.1
  have a : SI T (fun x => bit (name g.project x.val.2)) :=
    ⟨fun x => implement_le x.property.2,bits,fun x => x.property.2⟩
  have w : SI T (fun x => x.val.2) :=
    fromName g.projectPC (fun x => x.property.1) a
  let k := idn (t₀:=T) |>.left.left
  let p := (stable g.projectPC).ap (k.pair (w.ap ((k.pair idn.right.left).pair (num 0))))
  have z : SI T (fun x => indexedNeg g x.val.2) :=
    ((p.ifz (num 0) (idn.left.right.cut p)).eq idn.right.right).choose (num 1) (num 0)
  obtain ⟨e,h⟩ := z.2
  exact ⟨e,fun R x a c => h ⟨(R,x),a,c⟩⟩

def sampleCode (prime : Fn M) (e k : N M) :=
  Finite.comp e (plug (cp k (prime k)))

theorem sampleCode_inside {prime : Fn M} (h : Inside prime) (e : N M) :
    Inside (sampleCode prime e) := by
  have a : Computes prime Finite.const := (kon _).pair (ident.pair (kon _))
  have b : Computes prime plug := (kon _).pair (a.pair (kon _))
  have c := b.ap (ident.pair (Computes.self h))
  have d : Computes prime (sampleCode prime e) :=
    (kon _).pair ((kon e).pair (c.pair (kon 0)))
  exact d.1

theorem indexedNeg_spec (g : Arithmetic M) (prime : Fn M) (a : Inside x₀) (k : N M) :
    (fun i => indexedNeg g x₀ (cp (cp k (prime k)) i)) = bit (code (negRow g prime k x₀)) := by
  funext i
  have h := negPC g prime k (Computes.self a)
  have t : Inside (codeFn (negRow g prime k x₀)) :=
    ((Check.eq (h.ap ident.left) ident.right).choose (kon 1) (kon 0)).1
  rw [IU823FO.code,t.bit_tape]
  simp only [indexedNeg,lo_cp,hi_cp]
  change codeFn (negRow g prime k x₀) i = _
  unfold codeFn
  split <;> simp

theorem fixed_neg (g : Arithmetic M) {prime : Fn M} (h : Inside prime) (bits : N M) :
    ∃ sampler, Inside sampler ∧ ∀ R x, Inside x →
      Implements R bits (bit (name g.project x)) → ∀ k,
      Implements R (sampler k) (bit (code (negRow g prime k x))) := by
  obtain ⟨e,u⟩ := neg_machine g bits
  refine ⟨sampleCode prime e,sampleCode_inside h e,?_⟩
  intro R x a c k
  have v := fixed_comp (u R x a c) (plug_spec _ (cp k (prime k)))
  rw [indexedNeg_spec g prime a k] at v
  exact v

end Product

end Directed
