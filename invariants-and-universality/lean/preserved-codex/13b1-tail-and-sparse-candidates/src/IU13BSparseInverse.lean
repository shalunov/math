import IU13BSparseCorrespondence

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g)) (z₀ : Generic (tripleOrder A₀) (s₀.active g A₀))

open IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short


variable {Y₀ ρ : (s₀.world g).obj}
  (v₀ : Carrier (checkInclusion s₀.site (s₀.before g)) R a (segment V G Q) Y₀)
  (B₀ : Presentation (tripleOrder A₀))

include v₀ in
theorem inverse_link (m : Mounted s₀ X Y U H) (l : Link s₀ g A₀ Y₀ ρ) :
    let K := s₀.world g
    ∃ σ, ∀ {Z}, Generic (tripleOrder A₀) Z →
      Pull K B₀.carrier σ (Pull K Y₀ ρ Z) = Z := by
  intro K
  obtain ⟨σ,w⟩ := K.relate B₀.carrier Y₀ (push B₀.carrier (push ρ (K.env B₀.edges)))
    (fun s => ∀ v, K.mem v (s 2) → K.atPair (s 3) (s 1) v → K.atPair (s 4) v (s 0)) (by int16410)
  refine ⟨σ,?_⟩
  intro Z z
  ext c
  constructor
  · rintro ⟨a,p,⟨b,t,i,j⟩,r⟩
    exact z.weaker t i c ((B₀.edge _ _).mp
      (((w.2 _ _ a b).mp r) _ ((B₀.valid _).mpr (z.valid _ i)) j))
  intro i
  obtain ⟨p,u,r,t,b,e⟩ := place s₀ g A₀ m (z.valid _ i)
  have d := (v₀ _).mpr ⟨p,⟨r,t.2⟩,rfl⟩
  have a := (B₀.valid _).mpr (z.valid _ i)
  refine ⟨a,_,⟨d,_,i,(l _ d _ (z.valid _ i)).mpr ?_⟩,(w.2 _ _ a d).mpr ?_⟩
  · intro v j
    obtain rfl := ((s₀.it.conditions _).mp t.1).1.2.1 _ _ _ j b
    rw [e]
    exact IU11121.Forcing.self (z.valid _ i)
  intro y h k
  have q := (l _ d _ ((B₀.valid _).mp h)).mp k u b
  rw [e] at q
  exact (B₀.edge _ _).mpr q

end IU13B1.Sparse
