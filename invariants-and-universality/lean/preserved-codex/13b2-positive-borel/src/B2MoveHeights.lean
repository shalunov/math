import B2FreshExtension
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
variable {gs : Set V.obj} {z : Generic (levyOrder V δ) gs}

open IU13B1.Large

def highOffers (V : ZFCModel.{0}) (δ d A : V.obj) :=
  ∀ b, V.mem b δ → ∃ x, V.mem x δ ∧ V.mem x A ∧ V.mem b (V.app d x)

theorem height_comparison (h : V.Map d δ δ) :
    ∃ J, ∀ x y, V.mem x δ → V.mem y δ → (V.atPair J x y ↔ V.mem (V.app d x) (V.app d y)) := by
  obtain ⟨J,r⟩ := V.relate δ δ (V.env d) (fun s => ∃ a b,
    V.atPair (s 2) (s 0) a ∧ V.atPair (s 2) (s 1) b ∧ V.mem a b) (by sets16410)
  change V.Rel δ δ J (fun x y => ∃ a b, V.atPair d x a ∧ V.atPair d y b ∧ V.mem a b) at r
  refine ⟨J,fun x y v w => (r.2 x y v w).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,b,c,e,g⟩
    rwa [map_at h c,map_at h e]
  exact fun q => ⟨_,_,(h.2 _ v).2,(h.2 _ w).2,q⟩

theorem highOffers.rows (r : Inaccessible V δ) (h : V.Map d δ δ)
    (u : highOffers V δ d A) (l : ∀ x y, V.mem x δ → V.mem y δ →
      (V.atPair J x y ↔ V.mem (V.app d x) (V.app d y))) : freshRows V δ A J := by
  classical
  intro n p w m
  obtain ⟨R,b⟩ := V.relate n δ (push p (V.env d)) (fun s =>
    ∃ a, V.atPair (s 2) (s 0) a ∧ V.atPair (s 3) a (s 1)) (by sets16410)
  change V.Rel n δ R (fun i y => ∃ a, V.atPair p i a ∧ V.atPair d a y) at b
  obtain ⟨f,g,z⟩ := select b (by
    intro i k
    have v := m.2 _ k
    exact ⟨_,(h.2 _ v.1).1,_,v.2,(h.2 _ v.1).2⟩)
  have small : ∃ β, V.mem β δ ∧ ∀ i, V.mem i n → V.mem (V.app f i) β := by
    by_contra bad
    apply r.2.2.1.2.2 n (r.1.1.1 _ r.2.1 _ w)
    refine ⟨f,g,?_⟩
    intro x k
    by_contra no
    refine bad ⟨x,k,?_⟩
    intro i v
    rcases r.1.1.2.2 _ _ k (g.2 _ v).1 with a|a|a
    · exact (no ⟨i,v,.inl a⟩).elim
    · exact (no ⟨i,v,.inr a⟩).elim
    exact a
  obtain ⟨β,k,c⟩ := small
  obtain ⟨x,v,j,e⟩ := u β k
  refine ⟨x,v,j,?_⟩
  intro i t
  obtain ⟨a,q,y⟩ := z i t
  apply (l _ _ (m.2 _ t).1 v).mpr
  rw [map_at m q,map_at h y]
  exact r.1.1.2.1 _ (h.2 _ v).1 _ e _ (c _ t)


end IU13B2.Dyadic.InternalTree.Loom
