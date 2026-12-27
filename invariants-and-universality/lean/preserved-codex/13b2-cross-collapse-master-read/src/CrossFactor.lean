import CrossReconstruct
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

open FixLabels StemCode
variable {G : Set M.obj} {H : Set V.obj} {s J t K L a q N D : M.obj} {A : Stock M}

variable {Z : Set M.obj} {p b x y : M.obj}

def projection (M : ZFCModel.{0}) (Z : Set M.obj) : Set M.obj :=
  { p | ∃ a, M.ordered p a ∈ Z }

theorem lower_first (h : Triple A (M.ordered p a)) (v : IU11121.Forcing.Refines (first M) q p) :
    IU11121.Forcing.Refines (tripleOrder A) (M.ordered q a) (M.ordered p a) :=
  ⟨lower_hand h v,h,(step_simple _ _ _ _ _).mpr ⟨v.2.2,lower_edge v.2.2
    ((step_simple _ _ _ _ _).mp ((tripleOrder A).refl _ h)).2⟩⟩

theorem first_of_step (u : IU11121.Forcing.Refines (tripleOrder A) (M.ordered q b) (M.ordered p a)) :
    IU11121.Forcing.Refines (first M) q p :=
  ⟨(triple_simple.mp u.1).1,(triple_simple.mp u.2.1).1,((step_simple _ _ _ _ _).mp u.2.2).1⟩

def firstFilter (M : ZFCModel.{0}) (Z : Set M.obj) : Set M.obj :=
  { p | ∃ q ∈ projection M Z, IU11121.Forcing.Refines (first M) q p }

theorem projects (z : Generic (tripleOrder A) Z) (m : M.ordered p a ∈ Z) : p ∈ firstFilter M Z :=
  ⟨p,⟨a,m⟩,IU11121.Forcing.self (triple_simple.mp (z.valid _ m)).1⟩

theorem factor_first (z : Generic (tripleOrder A) Z) : Generic (first M) (firstFilter M Z) := by
  obtain ⟨P⟩ := triple_presentation A
  apply meets_generic (pres M)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro t ⟨_,_,j⟩
    exact ((pres M).valid _).mpr j.2.1
  · obtain ⟨t,ht⟩ := z.nonempty
    obtain ⟨p,a,_,_,_,rfl⟩ := z.valid _ ht
    exact ⟨_,projects z ht⟩
  · rintro x y ⟨p,hp,k⟩ _ w
    exact ⟨p,hp,k.trans (((pres M).edge _ _).mp w)⟩
  · rintro x y ⟨p,⟨u,hp⟩,px⟩ ⟨q,⟨v,hq⟩,qy⟩
    obtain ⟨t,ht,b,d⟩ := z.directed _ hp _ hq
    obtain ⟨r,f,_,_,_,rfl⟩ := z.valid _ ht
    exact ⟨_,projects z ht,((pres M).edge _ _).mpr ((first_of_step b).trans px),
      ((pres M).edge _ _).mpr ((first_of_step d).trans qy)⟩
  · intro S d
    obtain ⟨E,h⟩ := M.cut P.carrier (M.env S)
      (fun s => ∃ p a, s 0 = M.ordered p a ∧ M.mem p (s 1)) (by int16410)
    have dense : DenseOn M P.carrier P.edges E := by
      refine ⟨fun _ l => ((h _).mp l).1,?_⟩
      intro x hx
      obtain ⟨p,a,v,k,l,rfl⟩ := (P.valid _).mp hx
      obtain ⟨q,hq,t⟩ := d.2 _ (((pres M).valid _).mpr v)
      have u := lower_first ((P.valid _).mp hx) (((pres M).edge _ _).mp t)
      exact ⟨_,(h _).mpr ⟨(P.valid _).mpr u.1,q,a,rfl,hq⟩,(P.edge _ _).mpr u⟩
    obtain ⟨t,b,r⟩ := (to_meets P z).meets _ dense
    obtain ⟨p,a,rfl,m⟩ := ((h _).mp b).2
    exact ⟨p,m,projects z r⟩

end IU13B2.Dyadic.Cross
