import IU13BCodeColumns

namespace IU13B.ModelBT.Wadge.Projective.SyntaxTree
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU16410.ZFCModel.Bank13B2
open Line.Lz
variable {M E : ZFCModel.{0}} {o X U V A B D H R T Y W P J S Z F K L : M.obj}
  {a b c d e f g h i j k l m n r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


def Point (M : ZFCModel.{0}) (o h g u r : M.obj) :=
  ∀ i j, M.mem i o → M.mem j o → Candidate.Bit M h g r u i → Candidate.Bit M h g r u j → i = j

theorem pointed (p : Pairing M h) (l : Candidate.Tags M t s g u v)
    (m : Good M M.omega X U) :
    ∃ r, real M r ∧ Point M M.omega h g u r ∧ Represents M M.omega X h t g u r U := by
  obtain ⟨T,k,a,b,_,w⟩ := m
  obtain ⟨f,z,o⟩ := onto_of_small k.2.1 ⟨_,b⟩
  obtain ⟨i,n,e⟩ := o _ b
  obtain ⟨r,d,c⟩ := Candidate.writes p l z (M.singleton i) M.empty
  obtain ⟨R,q⟩ := Candidate.decode M h t r
  have y := Candidate.encoder_collapse q c k.1 z o
  have j := (c.args _ n).1.mp ((M.laws.pair_spec i i i).mpr (.inl rfl))
  have only (a) (v : M.mem a M.omega) (h' : Candidate.Bit M h g r u a) : a = i :=
    ((M.laws.pair_spec _ _ _).mp ((c.args _ v).1.mpr h')).elim id id
  exact ⟨r,d,fun _ _ x y a b => (only _ x a).trans (only _ y b).symm,
    R,i,a,⟨n,j,q.2,Candidate.founded_of_collapse y⟩,value y (e ▸ (z.2 _ n).2),w⟩

theorem function (a : Point M M.omega h g u r)
    (b : Represents M M.omega X h t g u r U) (c : Represents M M.omega X h t g u r V) :
    U = V := by
  obtain ⟨R,i,x,⟨m,p,q,w⟩,z,v⟩ := b
  obtain ⟨S,j,y,⟨n,l,s,_⟩,d,e⟩ := c
  obtain rfl := a _ _ m n p l
  have y' : Candidate.Val M M.omega R i y := by
    obtain ⟨F,f,k⟩ := d
    refine ⟨F,?_,k⟩
    intro j y hj h
    obtain ⟨r,t⟩ := f _ _ hj h
    constructor
    · exact fun _ hk u => r _ hk ((s _ _ hk hj).mpr ((q _ _ hk hj).mp u))
    intro b m
    obtain ⟨a,i,p,l⟩ := t _ m
    exact ⟨a,i,(q _ _ i hj).mpr ((s _ _ i hj).mp p),l⟩
  obtain rfl := Candidate.unique w m z y'
  exact unique v e

end IU13B.ModelBT.Wadge.Projective.SyntaxTree
