import IU13BStretchProlong

namespace IU13B1.Stretch
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3500000
open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G Z : Set M.obj} {I : N.obj}
open Cross InternalTree.Construction InternalTree InternalTree.Reading InternalTree.SyntaxAll
open IU13B1.Sparse IU13B1.Motion
variable {yes : Bool} {θ : Formula} {π τ σ δ : M.obj}


variable (v₀ : Projection M C E S R π)

variable {B' L' H' : N.obj} (v' : Fibre ι C E π G B' L') (g : Induced M T S R G)
    (cp : Closed M T C E S R π)

def FromRoot (M : ZFCModel.{0}) (C π f : M.obj) :=
  ∀ p v, M.mem p C → M.atPair f v p →
    ∃ a b l, M.app π p = M.ordered a b ∧ M.mem l a ∧ Checked M C l v

theorem new_graph (mp : M.Map π C S) :
    ∃ f, FromRoot M C π f ∧ ∀ p a b, M.mem p C → M.app π p = M.ordered a b →
      ∀ l, M.mem l a → ∃ v, Checked M C l v ∧ M.atPair f v p := by
  let W₀ := M.sUnion (M.sUnion (M.sUnion S))
  obtain ⟨B₀,h',k'⟩ := family (x := W₀) (fun i _ => labels_total M C i)
  obtain ⟨f₀,b'⟩ := M.relate (M.sUnion (M.sUnion B₀)) C (push B₀ (M.env π))
    (fun s => ∃ a d l p, M.atPair (s 3) (s 1) p ∧ p = M.ordered a d ∧
      M.mem l a ∧ M.atPair (s 2) l (s 0)) (by int16410)
  refine ⟨f₀,?_,?_⟩
  · intro p v j e₀
    obtain ⟨_,_,i',_,u'⟩ := b'.1 _ e₀
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) u'
    obtain ⟨a,d,l,_,eq,rfl,m',h₀⟩ := (b'.2 _ _ i' j).mp e₀
    exact ⟨a,d,l,map_at mp eq,m',B₀,h',h₀⟩
  intro p a d j eq l z
  have inside : M.mem (M.ordered a d) S := eq ▸ (mp.2 _ j).1
  have a₀ : M.mem l W₀ := (M.laws.union_spec _ _).mpr ⟨a,(M.laws.union_spec _ _).mpr
    ⟨M.pair a d,(M.laws.union_spec _ _).mpr ⟨_,inside,(M.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,
      (M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,z⟩
  obtain ⟨v,n'⟩ := k' l a₀
  exact ⟨_,⟨_,h',n'⟩,(b'.2 _ _ (second_bound n') j).mpr
    ⟨a,d,l,_,(mp.2 _ j).2,eq,z,n'⟩⟩

include v₀ in
theorem graph_transfer (u' : Image M R π Z G) (vis : Visible ι I Z)
    (ht : t ∈ Z) (ind : Induced M T C E Z) (d' : FromRoot M C π f)
    (pair : N.atPair (interpret N I (ι.j f)) (ι.j x) (ι.j y)) :
    ∃ a b, M.ordered a b ∈ G ∧ M.atPair a x y := by
  change N.mem (N.ordered (ι.j x) (ι.j y)) _ at pair
  rw [← ι.ordered] at pair
  obtain ⟨v,⟨p,i',j'⟩,e₀⟩ := (visible_members vis _ _).mp pair
  obtain ⟨a,c₁,z',eq,m',h'⟩ := d' p v (ind.valid _ i') j'
  have k' := ι.inj _ _ ((Sparse.label vis ht (ind.valid _ ht) h').symm.trans e₀)
  subst z'
  exact ⟨a,c₁,(u' _).mpr ⟨_,i',eq ▸ v₀.below.1 _ (v₀.map.2 _ (ind.valid _ i')).1⟩,m'⟩

end IU13B1.Stretch
