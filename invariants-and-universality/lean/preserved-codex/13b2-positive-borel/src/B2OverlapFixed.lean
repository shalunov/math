import B2OverlapImages
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}

def pinnedTree (V : ZFCModel.{0}) (T x y U : V.obj) :=
  ∀ z, V.mem z U ↔ V.mem z T ∧ ∃ n a b f, z = taggedWord V n a b f ∧
    takeBits V x n a ∧ takeBits V y n b

theorem pin_sections (V : ZFCModel.{0}) (T x y : V.obj) :
    ∃ U, pinnedTree V T x y U := by
  obtain ⟨U,h⟩ := V.cut T (push x (V.env y))
    (fun s => ∃ n a b f c d, c = V.ordered b f ∧ d = V.ordered a c ∧
      s 0 = V.ordered n d ∧ takeBits V (s 1) n a ∧ takeBits V (s 2) n b)
    (by unfold takeBits; int16410)
  refine ⟨U,fun z => (h z).trans (and_congr_right fun _ => ⟨?_,?_⟩)⟩
  · rintro ⟨_,_,_,_,_,_,rfl,rfl,r,t,v⟩
    exact ⟨_,_,_,_,r,t,v⟩
  rintro ⟨_,_,_,_,r,t,v⟩
  exact ⟨_,_,_,_,_,_,rfl,rfl,r,t,v⟩

theorem pinnedTree.retains (q : pinnedTree V T x y U) (ι : Inclusion V N₀)
    (h : ordinalProjection N₀ (ι.j γ) (ι.j T) (ι.j x) (ι.j y)) :
    ordinalProjection N₀ (ι.j γ) (ι.j U) (ι.j x) (ι.j y) := by
  obtain ⟨f,m,t⟩ := h
  refine ⟨_,m,?_⟩
  intro n i
  obtain ⟨w,m₀,b,a,c,_,_,_,s,l,rfl,rfl,rfl,p⟩ := t _ i
  refine ⟨w,m₀,b,_,_,_,_,_,s,l,rfl,rfl,rfl,?_⟩
  obtain ⟨z,k,e⟩ := (ι.members _ _).mp p
  obtain ⟨_,_,rfl,rfl,d⟩ := checked_word_pair ι e
  obtain ⟨_,_,rfl,rfl,d'⟩ := checked_word_pair ι d
  obtain ⟨_,_,rfl,rfl,rfl⟩ := checked_word_pair ι d'
  exact (ι.members _ _).mpr ⟨_,(q _).mpr ⟨k,_,_,_,_,rfl,
    (checked_slice ι).mp s,(checked_slice ι).mp l⟩,e⟩

end IU13B2.Dyadic.InternalTree.Loom
