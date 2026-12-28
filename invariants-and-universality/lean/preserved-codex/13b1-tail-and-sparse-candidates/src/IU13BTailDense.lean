import IU13BTailProjection

namespace IU13B1.Tail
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


variable (o : OrderOn V P L) (pr : Projections V P L)
    (i : V.mem a V.omegaTwo) (c : Cut V P a Q)
    (N : Presentation (internalOrder (cut_order o c)))
    (h : Generic (internalOrder (cut_order o c)) Z)
    (g : Generic (internalOrder o) G) (seg : Z = segment V G Q)
    {U₀ : (extension N h).obj} (w : Carrier (checkInclusion N h) P a Z U₀)

include pr i seg g h w
/-- Meets every dense set of the intermediate universe, including
sets that have no ground representative as a checked constant. -/
theorem dense {B : (extension N h).obj}
    (d : DenseOn (extension N h) U₀ ((checkInclusion N h).j L) B) :
    ∃ x ∈ G, (extension N h).mem ((checkInclusion N h).j x) B := by
  let e := checkInclusion N h
  obtain ⟨U,E,τ,k⟩ := membership N h P B
  obtain ⟨C,m⟩ := marks V P Q L U E τ
  obtain ⟨p,b,yes|no⟩ := g.ground C
  · obtain ⟨p₀,q,r,n,q₀,r₀,pq,pr₀,z,f⟩ := (m _).mp yes
    have y : q ∈ Z := seg.symm ▸ (show q ∈ segment V G Q from
      ⟨g.weaker _ b _ ⟨p₀,((c _).mp q₀).1,pq⟩,q₀⟩)
    exact ⟨r,g.weaker _ b _ ⟨p₀,r₀,pr₀⟩,(k _ r₀).mpr ⟨q,y,n,z,f⟩⟩
  have a₀ := inside o pr i c g seg _ b
  obtain ⟨x,t,v⟩ := d.2 _ ((w _).mpr ⟨p,a₀,rfl⟩)
  obtain ⟨r,r₀,rfl⟩ := (w _).mp (d.1 _ t)
  obtain ⟨q,q₀,n,w',f⟩ := (k _ r₀.1).mp t
  obtain ⟨y,y₀,yr,yq⟩ := amalgamate o pr i c h _ r₀ _ q₀
  have yp := o.transitive y r p y₀ r₀.1 a₀.1 yr ((e.graph _ _ _).mp v)
  exact (no y ⟨y₀,a₀.1,yp⟩ ((m y).mpr ⟨y₀,q,r,n,h.valid _ q₀,r₀.1,yq,yr,w',f⟩)).elim

end IU13B1.Tail
