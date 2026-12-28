import IU11121RowsSignedLaw
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def Agrees (V : ZFCModel.{0}) (i f g E : V.obj) :=
  ∀ x, V.mem x E ↔ V.mem x i ∧ V.app f x = V.app g x

theorem equality_set (mf : V.Map f i y) (mg : V.Map g i y) :
    ∃ E, Agrees V i f g E := by
  obtain ⟨E,h⟩ := V.cut i (push f (V.env g))
    (fun s => ∃ z, V.atPair (s 1) (s 0) z ∧ V.atPair (s 2) (s 0) z) (by int16410)
  exact ⟨_,fun x => (h x).trans (and_congr_right fun mx =>
    ⟨fun ⟨_,u,v⟩ => (map_at mf u).trans (map_at mg v).symm,
      fun eq => ⟨_,(mf.2 _ mx).2,eq.symm ▸ (mg.2 _ mx).2⟩⟩)⟩

def BorelAgreement (V : ZFCModel.{0}) (i b μ : V.obj) :=
  ∀ h, V.Map h i i → ∃ g E, Meas V.toSets i b i b g ∧ Agrees V i h g E ∧ IU11122.NoNullHull V b μ E

theorem interval_agreement (lb : Leb V.toSets i b μ) (agree : IU11122.RealAgreement V) :
    BorelAgreement V i b μ := by
  obtain ⟨S,f,g,iso⟩ := IU11122.signed_maps lb.1.1
  obtain ⟨c,rc⟩ := IU11122.signed_borel V S
  obtain ⟨ν,law,pushν⟩ := signed_law lb iso rc
  have ag := (IU11122.length_agreement_iff iso.signed rc law).mp
    ((IU11122.real_agreement_on iso.signed).mp agree)
  have mb := IU11122.phi_meas iso rc (interval_rays lb.1)
  have mc := unscale_meas lb.1 iso rc
  intro h mh
  obtain ⟨_,m1,e1⟩ := IU11122.compose_internal iso.forward mh
  obtain ⟨_,m2,e2⟩ := IU11122.compose_internal m1 iso.inverse
  obtain ⟨k,A,cont,sub,pos,eq⟩ := ag _ m2
  obtain ⟨_,m3,e3⟩ := measurable_follow mc (line_continuous_meas iso.signed rc cont)
  obtain ⟨t,mt,e4⟩ := measurable_follow m3 mb
  obtain ⟨E,hit⟩ := equality_set mh mt.1
  refine ⟨_,_,mt,hit,?_⟩
  rintro ⟨N,mN,zN,cov⟩
  obtain ⟨u,mu,pre⟩ := mb.2 _ mN
  have ng : Pre V.toSets i g u N := by
    intro x
    refine ⟨fun mx => ?_,?_⟩
    · have xi := event_subset lb.2.1.1 mN _ mx
      exact ⟨xi,(pre _).mpr ⟨(mc.1.2 _ xi).1,by
        rw [iso.right (IU11122.normalized_interval iso.interval xi)];exact mx⟩⟩
    rintro ⟨xi,m⟩
    have ma := ((pre _).mp m).2
    rwa [iso.right (IU11122.normalized_interval iso.interval xi)] at ma
  refine pos ⟨u,mu,(pushν _ _ mu mN ng).trans zN,?_⟩
  intro y my
  have ys := sub y my
  have xi := (mb.1.2 _ ys).1
  refine (pre _).mpr ⟨ys,cov _ ((hit _).mpr ⟨xi,?_⟩)⟩
  rw [e4 _ xi,e3 _ xi,iso.left ((iso.signed _).mp ys),eq y my,e2 _ ys,e1 _ ys,
    iso.right (IU11122.normalized_interval iso.interval (mh.2 _ xi).1)]

end
end IU11121.Spectra.FreshRows
