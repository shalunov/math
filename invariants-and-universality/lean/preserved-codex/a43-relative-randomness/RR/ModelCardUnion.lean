import RR.ModelCanonical
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery

variable {F : N M → Real M → Prop} {Z : N M → Prop}
def meeting (Z : N M → Prop) (F : N M → Real M → Prop) (x : Real M) :=
  ∃ z, Z z ∧ F z x

theorem sectionsD (d : ChoiceDef M F) (f : Inside a) (n : N M) :
    SeqDef M (fun i => slice (F (a i)) n) := by
  intro Γ A I J u v
  apply D.exR
  let x := RV.view (V.last A)
  exact (v.up.eq (cylD x (Num.const _))).and (d ((FnV.fixed f).call u.up) x)

theorem meet_card (d : ChoiceDef M F) (c : Card Z k) (l : ∀ z, Z z → Local n (F z))
    (u : ∀ x i j, Z i → Z j → F i x → F j x → i = j)
    (h : ∀ z, Z z → size (F z) n = m) :
    size (meeting Z F) n = times k m := by
  obtain ⟨G,b⟩ := c
  let a := val M G
  have t : Inside a := fnVal M G
  have card (i) (v : i < k) : Card (slice (F (a i)) n) m := by
    rw [← h (a i) (b.has v)]
    exact size_card (fun x => d (Num.const _) x) n
  have p := pile_card (sectionsD d t n) (inside_const m) card
  apply Card.value
  apply p.map (f:=hi) (graph_exists (Num.norm (V.root M)).hi)
  · rintro _ _ ⟨i,_,s,⟨x,rfl,g⟩,rfl⟩ ⟨j,_,q,⟨y,rfl,r⟩,rfl⟩ e
    rw [hi_cp,hi_cp] at e
    have w : Agree x y n := agreeCyl (by rw [e];exact own _ _)
    have z := u y _ _ (b.has s) (b.has q) (l _ (b.has s) x y w g) r
    rw [e,b.1 _ _ s q z]
  intro w
  constructor
  · rintro ⟨x,rfl,z,r,g⟩
    obtain ⟨i,q,rfl⟩ := (b.2 _).mp r
    exact ⟨_,⟨_,_,q,⟨x,rfl,g⟩,rfl⟩,hi_cp _ _⟩
  rintro ⟨_,⟨i,_,q,⟨x,rfl,g⟩,rfl⟩,rfl⟩
  exact ⟨x,hi_cp _ _,_,b.has q,g⟩

end Lottery

end Listing
end RR.Internal
