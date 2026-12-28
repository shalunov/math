import IU13BStretchRun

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

def Image (M : ZFCModel.{0}) (R π : M.obj) (Z G : Set M.obj) :=
  ∀ s, s ∈ G ↔ ∃ p ∈ Z, M.atPair R (M.app π p) s

include v₀ v' g in
theorem Fibre.exact_filter (k' : Agenda M T C E S R π w) (out : Done N B' L' (ι.j w) (ι.j t) H') :
    ∃ Z, Visible ι H' Z ∧ Induced M T C E Z ∧ t ∈ Z ∧ Image M R π Z G := by
  let Z : Set M.obj := {p | N.mem (ι.j p) H'}
  have mem {p} (hp : p ∈ Z) : M.mem p C ∧ M.app π p ∈ G := by
    obtain ⟨q,a',b',e'⟩ := (v'.points _).mp (out.inside _ hp)
    obtain rfl := ι.inj _ _ e'
    exact ⟨a',b'⟩
  have hits (X) (hx : M.mem X T) : ∃ p ∈ Z, Decision M E R π X p := by
    obtain ⟨i,hi,b'⟩ := k'.2.2.2 _ hx
    obtain ⟨x,hx',j⟩ := out.resolves _ ((Reading.digit ι _).mpr ⟨_,hi,rfl⟩)
    obtain ⟨p,_,_,rfl⟩ := (v'.points _).mp (out.inside _ hx')
    exact ⟨p,hx',((b' p).mp (((transfer_schedule ι k').2 _ hi p).mp j)).2⟩
  refine ⟨Z,?_,⟨fun _ a' => (mem a').1,?_,?_,?_⟩,out.start,?_⟩
  · intro p
    constructor
    · intro k
      obtain ⟨x,_,_,rfl⟩ := (v'.points _).mp (out.inside _ k)
      exact ⟨x,k,rfl⟩
    exact fun ⟨_,k,a'⟩ => a' ▸ (show N.mem _ H' from k)
  · intro p hp q eq
    have vq := g.up _ (mem hp).2 _ (v₀.mono _ _ eq)
    have j' := (v'.points _).mpr ⟨_,(v₀.above.2.1 _ _ eq).2,vq,rfl⟩
    exact out.up _ hp _ ((v'.edge _ _ (out.inside _ hp) j').mpr eq)
  · intro p hp q hq
    obtain ⟨r',h',i',j'⟩ := out.dir _ hp _ hq
    obtain ⟨r,_,_,rfl⟩ := (v'.points _).mp (out.inside _ h')
    exact ⟨_,h',(v'.edge _ _ (out.inside _ h') (out.inside _ hp)).mp i',
      (v'.edge _ _ (out.inside _ h') (out.inside _ hq)).mp j'⟩
  · intro X hx
    obtain ⟨p,hp,a',_⟩ := hits _ hx
    exact ⟨_,hp,a'⟩
  intro s
  constructor
  · intro hs
    obtain ⟨p,hp,_,r,eq,alt⟩ := hits s (k'.2.1 _ (g.valid _ hs))
    obtain rfl := map_at v₀.map eq
    obtain ⟨_,_,i',j'⟩ := g.dir _ (mem hp).2 _ hs
    exact ⟨_,hp,alt.resolve_right (fun n' => n' _ i' j')⟩
  exact fun ⟨p,hp,i'⟩ => g.up _ (mem hp).2 _ i'

end IU13B1.Stretch
