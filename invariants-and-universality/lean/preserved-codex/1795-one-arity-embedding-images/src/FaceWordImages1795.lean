import GuestBlock1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Images
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {P A E F D₀ Z δ ν h i k t x y z w b a f β table : S.{u}}
  {g d : Raw.{u}} {H : Hosts V} {N : Clock O}
variable {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}
  {n : ℕ} {p : Fin n ≃ I} {C : ResultCode M V κ Rl}

abbrev FaceVectors (V : S.{u}) (M : Hull.{u}) (X : I → Type u) (g : Raw.{u}) (P A : S.{u}) :=
  Vectors V (axisSet M (TaggedFace X)) (segment M ℵ₀) g P A

def sumAt (g : Raw.{u}) (M : Hull.{u}) (X : I → Type u) (p : Fin n ≃ I)
    (A : S.{u}) (x : Tuple (Axes X M)) (k z : S.{u}) :=
  block g A k (IU1795.Ordinary.slot X M x) (List.ofFn p) z

structure WordImages (H : Hosts V) (M : Hull.{u}) (X : I → Type u) (p : Fin n ≃ I)
    (h : S.{u}) (g d : Raw.{u}) (P A E F : S.{u}) : Prop where
  points : PointImages H h (axisSet M (TaggedFace X)) (segment M ℵ₀) g d P A E F
  total : ∀ x : Tuple (Axes X M), ∀ k ∈ segment M ℵ₀, ∃ z ∈ g.X,
    sumAt g M X p A x k z ∧ ∃ u ∈ H.pool, H.pt h u ∧ pairSet z u ∈ E ∧
      H.actual h F k (IU1795.Ordinary.slot X M x) (List.ofFn p) u
  read : ∀ x : Tuple (Axes X M), ∀ k ∈ segment M ℵ₀, ∀ z, sumAt g M X p A x k z →
    ∀ u, H.actual h F k (IU1795.Ordinary.slot X M x) (List.ofFn p) u ↔ pairSet z u ∈ E
  unique : ∀ x : Tuple (Axes X M), ∀ k ∈ segment M ℵ₀, ∀ u w,
    H.actual h F k (IU1795.Ordinary.slot X M x) (List.ofFn p) u →
    H.actual h F k (IU1795.Ordinary.slot X M x) (List.ofFn p) w → u.Equiv w

theorem wordImages (c : Frame V m) (dom : DomainsIn V θ v) (p : Fin n ≃ I)
    (s : AdditiveGuest V g) (q : Hom V g d E) (vct : FaceVectors V M X g P A)
    (law : (d.indexed K β).Laws V K) (r : Reads H h (d.indexed K β)) :
    ∃ F, WordImages H M X p h g d P A E F := by
  obtain ⟨F,img⟩ := pointImages c s q law r vct
  refine ⟨F,img,?_,fun _ _ _ _ u => readBlock s q law r vct img u,
    fun x _ hk _ _ => actualUnique s q law r vct img hk (dom.faceMem x)⟩
  intro x k hk
  obtain ⟨z,hz,u⟩ := blockTotal s vct hk (dom.faceMem x) (List.ofFn p)
  exact ⟨z,hz,u,actualImage s q law r vct img u⟩

theorem listedWords (c : Frame V m) (dom : DomainsIn V θ v) (p : Fin n ≃ I)
    (norm : Normalized C J L Y H) (hh : h ∈ J)
    (entry : Normalize.Entry V (segment M κ) L Y h (d.indexed (segment M κ) β))
    (s : AdditiveGuest V g) (q : Hom V g d E) (vct : FaceVectors V M X g P A) :
    ∃ F, WordImages H M X p h g d P A E F :=
  wordImages c dom p s q vct entry.laws (norm.hosts h hh _ entry).1

end IU1795.Ordinary.Images
end
