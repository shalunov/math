import IU13BBranchActual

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


/-- Images along one increasing map, including ties in the input tuple. -/
def Change (M : ZFCModel.{0}) (a f g : M.obj) :=
  ∀ i y, M.atPair f i y → ∃ z, M.atPair a y z ∧ M.atPair g i z

def Big (M : ZFCModel.{0}) (κ μ A f R : M.obj) :=
  ∃ X, M.mem X μ ∧ ∀ a g, Rising M a κ X → M.Map g A κ → Change M a f g → M.mem g R

theorem compose (v : M.Map f A Y) (w : M.Map a Y X) :
    ∃ g, M.Map g A X ∧ Change M a f g := by
  obtain ⟨_,r⟩ := M.relate A X (push f (M.env a))
    (fun t => ∃ y, M.atPair (t 2) (t 0) y ∧ M.atPair (t 3) y (t 1)) (by int16410)
  change M.Rel _ _ _ (fun i z => ∃ y, M.atPair f i y ∧ M.atPair a y z) at r
  obtain ⟨g,m,j⟩ := select r (by
    intro i h
    obtain ⟨q,y⟩ := v.2 _ h
    obtain ⟨l,b⟩ := w.2 _ q
    exact ⟨_,l,_,y,b⟩)
  refine ⟨g,m,?_⟩
  intro i y k₀
  have b₀ := (pair_domain v k₀).1
  obtain ⟨_,k,l⟩ := j _ b₀
  rw [← map_at v k₀, map_at v k]
  exact ⟨_,l,(m.2 _ b₀).2⟩

theorem Change.equal (h : Change M a f g) (v : M.Map f A Y) (w : M.Map a Y X)
    (m : M.Map g A Z) (b : M.mem i A) : M.app g i = M.app a (M.app f i) := by
  obtain ⟨z,j,k⟩ := h _ _ (v.2 _ b).2
  exact (map_at m k).trans (map_at w j).symm

theorem Change.unique (h : Change M a f g) (l : Change M a f z) (v : M.Map f A Y)
    (w : M.Map a Y X) (m : M.Map g A Z) (b : M.Map z A Z) : g = z :=
  Wadge.map_eq m b (fun _ i => (h.equal v w m i).trans (l.equal v w b i).symm)

end IU13B1.Towers
