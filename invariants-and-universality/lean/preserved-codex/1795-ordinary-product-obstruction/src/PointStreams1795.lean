import TestBasis1795

/-! Starting with internal host points indexed by a face and a natural,
choose labels simultaneously. Neither the streams nor their encodings
are auxiliary inputs. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V : SetObj.{u}}
variable {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}} {p q : A → Prop}
variable {O K Rl : S.{u}}
variable {h a b t s i j w r : A → S.{u}} 
namespace Hosts
variable (H : Hosts V) (C : Coding V O K Rl)
  {L : List S.{u}} {host arg key seq token argSlot time value : S.{u}}

variable {Z F e : S.{u}} {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]

def pointData (O host Z F : S.{u}) :=
  F ∈ V ∧ ∀ z ∈ Z, ∀ i ∈ O, ∃ x ∈ H.pool, H.pt host x ∧ pairSet (pairSet z i) x ∈ F

def coordinate (host key seq F z i b : S.{u}) :=
  ∃ x ∈ H.pool, pairSet (pairSet z i) x ∈ F ∧ H.represents C host seq x key b

theorem coordinateD (hh : T c R h) (hj : T c R j) (hs : T c R s) (hf : F ∈ V)
    (hz : T c R z) (hi : T c R i) (hb : T c R b) :
    D c R (fun w => H.coordinate C (h w) (j w) (s w) F (z w) (i w) (b w)) :=
  (con c H.poolIn).some (((con c hf).edge (hz.wk.pair hi.wk) (var c)).and
    (H.representsD C hh.wk hs.wk (var c) hj.wk hb.wk))

def sequenceGraph (host key seq F z t : S.{u}) :=
  ∀ i ∈ O, ∀ b ∈ K, pairSet i b ∈ t ↔ leastAt K (H.coordinate C host key seq F z) i b

theorem sequenceD (c : Frame V m) (hh : host ∈ V) (hj : key ∈ K) (hs : seq ∈ C.streams)
    (hf : F ∈ V) : Relation c (H.sequenceGraph C host key seq F) := by
  intro A R x y hx hy
  have body {A : Type (u+2)} {R : Env B → A → Prop} {a i b : A → S.{u}}
      (u : T c R a) (v : T c R i) (w : T c R b) :
      D c R (fun z => H.coordinate C host key seq F (a z) (i z) (b z)) :=
    H.coordinateD C (con c hh) (con c (c.down C.kappa hj)) (con c (c.down C.streamsIn hs)) hf u v w
  exact (con c C.omega).graphSpec (con c C.kappa) hy
    (p' := fun w => leastAt K (H.coordinate C host key seq F (x w)))
    ((body hx.wk.wk (var c).wk (var c)).and ((con c C.kappa).all
      (((var c).mem (var c).wk).imp (body hx.wk.wk.wk (var c).wk.wk (var c)).neg)))

theorem pointStreams (c : Frame V m) (ord : PresentedOrdinal K ι) (hh : host ∈ V)
    (g : H.Basis C host e) (hj : key ∈ K) (hs : seq ∈ C.streams)
    (test : H.test O K host key seq) (hz : Z ∈ V) (f : H.pointData O host Z F) :
    ∃ T ∈ V, SetFunction Z C.streams T ∧
      ∀ z ∈ Z, ∀ t ∈ C.streams, pairSet z t ∈ T →
        ∀ i ∈ O, ∃ b ∈ K, pairSet i b ∈ t ∧ H.coordinate C host key seq F z i b := by
  have maps : MapsTo Z C.streams (H.sequenceGraph C host key seq F) := by
    intro z h
    have d : Relation c (H.coordinate C host key seq F z) := fun i b =>
      H.coordinateD C (con c hh) (con c (c.down C.kappa hj)) (con c (c.down C.streamsIn hs)) f.1
        (con c (c.down hz h)) i b
    have total (i) (hi : i ∈ O) : ∃ b ∈ K, H.coordinate C host key seq F z i b := by
      obtain ⟨x,hx,px,q⟩ := f.2 z h i hi
      obtain ⟨b,hb,r⟩ := H.representsExists C c ord hh hj hs test g.cancel hx px (g.translates x hx px)
      exact ⟨b,hb,x,hx,q,r⟩
    obtain ⟨t,ht,u,w⟩ := leastGraph c C.kappa ord C.omega d total
    have fn (z) (v : z ∈ C.streams) := (C.funs _ (c.down C.streamsIn v)).mp v
    exact ⟨⟨t,(C.funs t ht).mpr u,w⟩,fun _ a _ b p q =>
      graphEq (r := leastAt K (H.coordinate C host key seq F z)) ⟨fn _ a,p⟩ ⟨fn _ b,q⟩⟩
  obtain ⟨T,hT,u,w⟩ := Relation.graph (H.sequenceD C c hh hj hs f.1) hz C.streamsIn maps
  refine ⟨T,hT,u,fun z h t ht edge i hi => ?_⟩
  have fn := (C.funs _ (c.down C.streamsIn ht)).mp ht
  obtain ⟨b,hb,e⟩ := (fn.2 _ hi).1
  exact ⟨b,hb,e,((((w z h t ht).mp edge) _ hi _ hb).mp e).1⟩

end Hosts

end IU1795.Ordinary
end
