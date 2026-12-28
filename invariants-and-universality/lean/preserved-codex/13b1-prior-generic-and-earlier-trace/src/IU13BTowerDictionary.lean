import IU13BTowerSigned

namespace IU13B1.Towers
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}


def Spelling (M : ZFCModel.{0}) (d A v f : M.obj) :=
  ∀ i b, M.mem i A → M.atPair d i b → ∀ a, M.atPair f i a → M.atPair v b a

def ListsRow (M : ZFCModel.{0}) (o F d κ μ D v U : M.obj) :=
  ∃ n A f, M.mem n o ∧ M.Map v n o ∧ Slice M F d n A ∧ M.Map f A o ∧
    Spelling M d A v f ∧ ∀ R, M.mem R U ↔ M.mem R D ∧ Big M κ μ A f R

theorem ListsRow.unique (m : M.Map d F M.omega)
    (h : ListsRow M M.omega F d κ μ D v U) (l : ListsRow M M.omega F d κ μ D v V) :
    U = V := by
  obtain ⟨n,A,f,_,a,b,c,e,k⟩ := h
  obtain ⟨r,B,g,_,p,q,t,s,y⟩ := l
  obtain rfl : n = r := M.laws.ext _ _ (fun i =>
    ⟨fun u₀ => (pair_domain p (a.2 _ u₀).2).1, fun u₀ => (pair_domain a (p.2 _ u₀).2).1⟩)
  obtain rfl : A = B := M.laws.ext _ _ fun i => (b _).trans (q _).symm
  obtain rfl : f = g := Wadge.map_eq c t fun i j => by
    have x₀ := (m.2 _ ((b _).mp j).1).2
    exact (map_at a (e _ _ j x₀ _ (c.2 _ j).2)).symm.trans (map_at a (s _ _ j x₀ _ (t.2 _ j).2))
  exact M.laws.ext _ _ fun i => (k _).trans (y _).symm

def Dictionary (M : ZFCModel.{0}) (F d κ μ P S : M.obj) :=
  M.AtMost S M.omega ∧ ∀ U, M.mem U S ↔
    ∃ v, ListsRow M M.omega F d κ μ (M.power (M.power P)) v U

end IU13B1.Towers
