import IU13BGapReverse

namespace IU13B1.Gap
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}

open IU13B1.Prior


def ApartEarlier (V : ZFCModel.{0}) (P L t r p : V.obj) :=
  ∃ i x, V.mem i t ∧ Bank13B2.Prefix V p i x ∧ ¬Bank13B2.common V P L r x

def Distinguishes (V : ZFCModel.{0}) (P L t p q D : V.obj) :=
  ∀ r, V.mem r D ↔ V.mem r P ∧ ((V.atPair L r p ∧ V.atPair L r q) ∨
    ApartEarlier V P L t r p ∨ ApartEarlier V P L t r q)

theorem away (ordr : OrderOn V P L) (g : Generic (internalOrder ordr) G)
    (hp : V.mem p P) (ng : p ∉ G) : ∃ r ∈ G, ¬Bank13B2.common V P L r p := by
  obtain ⟨D,h⟩ := V.cut P (push P (push L (V.env p)))
    (fun s => (V.atPair (s 2) (s 0) (s 3) ∧ V.atPair (s 2) (s 0) (s 3)) ∨
      ¬ ∃ u, V.mem u (s 1) ∧ V.atPair (s 2) u (s 0) ∧ V.atPair (s 2) u (s 3) ∧
        V.atPair (s 2) u (s 3)) (by int16410)
  have f : Reading.Fork V P L p p D := h
  obtain ⟨r,m,b⟩ := ((meeting_iff ordr).mp g).meets _ (fork_dense ordr f)
  have e := ((f _).mp m).2.resolve_left (fun l => ng (g.weaker _ b _ ⟨g.valid _ b,hp,l.1⟩))
  exact ⟨_,b,fun ⟨u,y,w,v⟩ => e ⟨u,y,w,v,v⟩⟩

theorem refine_away (o : OrderOn V P L)
    (mr : V.mem r P) (ms : V.mem s P)
    (le : V.atPair L s r) (h : ApartEarlier V P L t r p) : ApartEarlier V P L t s p := by
  obtain ⟨i,x,l,u,v⟩ := h
  refine ⟨i,x,l,u,?_⟩
  rintro ⟨z,m,h₀,h₁⟩
  exact v ⟨z,m,o.transitive _ _ _ m ms mr h₀ le,h₁⟩

end IU13B1.Gap
