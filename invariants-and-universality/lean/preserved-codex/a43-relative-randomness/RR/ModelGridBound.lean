import RR.ModelGridAnswer
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {τ : N M}
variable {o : Op M} {e : N M} {baseTape : Real M}

open Representation Joint
variable {B R T U X Y : Real M} {p₁ q₁ : Op M}

variable {α β γ δ ε ζ η : Fn M}

theorem bounded_decoders (s : Inside g) (o : Op M) (l : N M) :
    ∃ r, ∀ e, e < l → Hits o (record g) e → ∃ y, y ≤ r ∧ Decoded o g e y := by
  let P := fun e y => Hits o (record g) e → Decoded o g e y
  have p : SeqDef M P :=
    fun i j => (Consumer.hitsD o (RV.const _) i).imp (decodedD s o i j)
  obtain ⟨z,t⟩ := finite_witness p l (by
    intro e _
    by_cases h : Hits o (record g) e
    · obtain ⟨y,d⟩ := decoded s h
      exact ⟨y,fun _ => d⟩
    exact ⟨0,fun c => (h c).elim⟩)
  obtain ⟨r,b⟩ := finite_bound (look_in z) l
  exact ⟨r,fun e u h => ⟨_,b e u,t e u h⟩⟩

def programLength (m : N M) := S (cp m (cp m (pow (mesh m))))

theorem programLengthPC (M : Model.{u}) : Computes (Null M) (programLength (M:=M)) :=
  (ident.pair (ident.pair (shiftPC (kon 1) (meshPC ident)))).succ

theorem mesh_listed (p : τ ≤ m) (v : k₀ < pow (mesh m)) :
    cp τ (cp m k₀) < programLength m :=
  ltS.mpr (cpMono p (cpMono (refl _) (.inr v)))

theorem mesh_in_list (p : τ ≤ m) (u : m < n) (v : k₀ < pow (mesh m)) :
    cp τ (cp m k₀) < programLength n :=
  ltS.mpr (cpMono (ll p (.inr u)) (cpMono (.inr u) (ll (.inr v)
    (Radius.pow_mono (monoS (monoS (sum_mono (.inr u) (monoS (.inr u)))))))))

end RR.Internal.Cubical
