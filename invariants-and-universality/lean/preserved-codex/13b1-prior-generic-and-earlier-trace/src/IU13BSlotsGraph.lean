import IU13BSlotsCone

namespace IU13B1.Slots
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f i j k m n p q r s t u v w x y : M.obj}
set_option maxHeartbeats 3500000
open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G Z : Set M.obj} {I : N.obj}
open Cross InternalTree.Construction InternalTree InternalTree.Reading InternalTree.SyntaxAll
open IU13B1.Sparse IU13B1.Motion
variable {yes : Bool} {θ : Formula} {π τ σ δ : M.obj}

open IU13B1.Stretch
variable {π₀ E₀ S₀ J : M.obj}

open IU11121.Forcing.Syntax IU13B.ModelBT.Wadge.Projective.Candidate

open IU13B1.PrefixFilter
variable {L O ρ η μ : M.obj}




def GraphRows (M : ZFCModel.{0}) (C π L f : M.obj) :=
  ∀ p v, M.mem p C → M.atPair f v p →
    ∃ a b l, M.atPair L (M.app π p) (M.ordered a b) ∧ M.mem l a ∧ Checked M C l v

theorem slot_graph (h : Table M S R U H L) (mp : M.Map π C S) :
    ∃ f, GraphRows M C π L f ∧ ∀ p a b, M.mem p C → M.atPair L (M.app π p) (M.ordered a b) →
      ∀ l, M.mem l a → ∃ v, Checked M C l v ∧ M.atPair f v p := by
  let W₀ := M.sUnion (M.sUnion (M.sUnion U))
  obtain ⟨B₀,h',k'⟩ := family (x := W₀) (fun i _ => labels_total M C i)
  obtain ⟨f₀,b'⟩ := M.relate (M.sUnion (M.sUnion B₀)) C (push B₀ (push π (M.env L)))
    (fun s => ∃ a d l q t, M.atPair (s 3) (s 1) q ∧ M.atPair (s 4) q t ∧ t = M.ordered a d ∧
      M.mem l a ∧ M.atPair (s 2) l (s 0)) (by int16410)
  refine ⟨f₀,?_,?_⟩
  · intro p v i e₀
    obtain ⟨_,_,i',_,u'⟩ := b'.1 _ e₀
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) u'
    obtain ⟨a,d,l,_,_,eq,hit,rfl,m',h₀⟩ := (b'.2 _ _ i' i).mp e₀
    exact ⟨a,d,l,(map_at mp eq).symm ▸ hit,m',B₀,h',h₀⟩
  intro p a d i l' l z
  have inside := (h.typed _ _ l').2
  have a₀ : M.mem l W₀ := (M.laws.union_spec _ _).mpr ⟨a,(M.laws.union_spec _ _).mpr
    ⟨M.pair a d,(M.laws.union_spec _ _).mpr ⟨_,inside,(M.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,
      (M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,z⟩
  obtain ⟨v,n'⟩ := k' l a₀
  exact ⟨_,⟨_,h',n'⟩,(b'.2 _ _ (second_bound n') i).mpr
    ⟨a,d,l,_,_,(mp.2 _ i).2,l',rfl,z,n'⟩⟩

theorem graph_at (jt : Restriction M C E a S R π) (u' : Motion.View M S Z = Active M S L G)
    (vis : Visible ι I Z) (ht : t ∈ Z) (ind : Induced M T C E Z) (d' : GraphRows M C π L f)
    (pair : N.atPair (interpret N I (ι.j f)) (ι.j x) (ι.j y)) :
    ∃ a b, M.ordered a b ∈ G ∧ M.atPair a x y := by
  change N.mem (N.ordered (ι.j x) (ι.j y)) _ at pair
  rw [← ι.ordered] at pair
  obtain ⟨v,⟨p,i',j'⟩,e₀⟩ := (visible_members vis _ _).mp pair
  obtain ⟨a',c₁,z',eq,m',h'⟩ := d' p v (ind.valid _ i') j'
  have k' := ι.inj _ _ ((Sparse.label vis ht (ind.valid _ ht) h').symm.trans e₀)
  subst z'
  have at_p := PrefixFilter.projected jt ind p i'
  rw [u'] at at_p
  exact ⟨a',c₁,at_p.2 _ eq,m'⟩

end IU13B1.Slots
