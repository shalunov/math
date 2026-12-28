import IU13BSparseAccess

namespace IU13B1.Sparse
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
variable {M : ZFCModel.{0}} {w : Stock V} {w' : Stock M}


variable (s : Cross.Stage V P L T D Q R V.empty)
variable (m : Mounted s X Y U H) {Z' : Set V.obj}

include m in
theorem root_visible [Countable V.obj] (z : Generic (tripleOrder w) Z')
    (k : Starts V Q R G Z') {O : IU11121.Forcing.Order V.toSets}
    (N : Presentation O) (g : Generic O G) :
    ∃ y, Visible (checkInclusion N g) (g.name y) Z' := by
  obtain ⟨A⟩ := triple_presentation w
  obtain ⟨B,tr,i⟩ := ground_transitive_cover V R
  obtain ⟨_,b,d⟩ := Fragment.Read.evaluate tr Q
  have h {p u} (l : V.mem p R) (e : V.atPair p V.empty u) :
      V.atPair b u (interpret V Q u) := by
    have j := (Fragment.components tr (tr _ (tr _ i _ l) _ e)).2
    rw [interpret,←(interprets _ _ _).choose_spec _ _ _ d j]
    exact (d.map.2 _ j).2
  obtain ⟨ρ,t⟩ := V.relate A.carrier R (push V.empty (V.env b))
    (fun u => ∃ x, V.atPair (u 1) (u 2) x ∧ V.atPair (u 3) x (u 0)) (by int16410)
  obtain ⟨y,a⟩ := represents N A.carrier ρ
  refine ⟨y,?_⟩
  have eq : Pull V A.carrier ρ G = Z' := by
    ext c
    constructor
    · rintro ⟨v,p,l,r⟩
      obtain ⟨_,_,_,j,w⟩ := t.1 _ r
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) w
      obtain ⟨x,f,q⟩ := (t.2 _ _ v j).mp r
      have val : interpret V Q x = c := (map_at d.map (h j f)).symm.trans (map_at d.map q)
      exact val ▸ (k p j).mp l x f
    intro v
    obtain ⟨p,u,j,x,l⟩ := every_slot s m _ (z.valid _ v)
    have u₀ := (A.valid _).mpr (z.valid _ v)
    exact ⟨u₀,p,(read_slot s k j x).mpr (l.symm ▸ v),
      (t.2 _ _ u₀ j).mpr ⟨u,x,l ▸ h j x⟩⟩
  exact eq ▸ a g

end IU13B1.Sparse
