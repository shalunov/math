import IU11121RowsStandardGN
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem signed_agreement (lb : Leb V.toSets i b μ) (ag : BorelAgreement V i b μ) :
    IU11122.RealAgreement V := by
  obtain ⟨S,f,g,iso⟩ := IU11122.signed_maps lb.1.1
  obtain ⟨c,rc⟩ := IU11122.signed_borel V S
  obtain ⟨ν,law,pushν⟩ := signed_law lb iso rc
  have mb := IU11122.phi_meas iso rc (interval_rays lb.1)
  have mc := unscale_meas lb.1 iso rc
  refine ⟨S,iso.signed,?_⟩
  intro h mh
  obtain ⟨_,m1,e1⟩ := IU11122.compose_internal iso.inverse mh
  obtain ⟨_,m2,e2⟩ := IU11122.compose_internal m1 iso.forward
  obtain ⟨k,A,mk,eq,pos⟩ := ag _ m2
  obtain ⟨_,m3,e3⟩ := measurable_follow mb mk
  obtain ⟨t,mt,e4⟩ := measurable_follow m3 mc
  obtain ⟨E,hit⟩ := equality_set mh mt.1
  have sub : V.sub E S := fun _ m => ((hit _).mp m).1
  have pos' : IU11122.NoNullHull V c ν E := by
    rintro ⟨N,mN,zN,cov⟩
    obtain ⟨u,mu,pre⟩ := mc.2 _ mN
    refine pos ⟨u,mu,(pushν _ _ mN mu pre).symm.trans zN,?_⟩
    intro x mx
    obtain ⟨xi,ek⟩ := (eq _).mp mx
    have ys := (mc.1.2 _ xi).1
    refine (pre _).mpr ⟨xi,cov _ ((hit _).mpr ⟨ys,?_⟩)⟩
    rw [e4 _ ys,e3 _ ys,iso.right (IU11122.normalized_interval iso.interval xi),
      ← ek,e2 _ xi,e1 _ xi,iso.left ((iso.signed _).mp (mh.2 _ ys).1)]
  obtain ⟨_,T,a,_,op,_,dif,cont,cap,outer,len⟩ :=
    IU11122.lusin_positive_piece iso.signed rc law mt sub pos'
  have ne : a ≠ V.empty := by
    intro eq'
    exact outer ⟨_,sigma_empty law.1.1,law.1.2.2.2.1,by rw [eq'];exact fun _ m => m⟩
  obtain ⟨y,my⟩ := inhabited_of_ne (V:=V) ne
  obtain ⟨l,cl,read⟩ := IU11122.closed_line_extension iso.signed op dif cont ((cap y).mp my).2
  exact ⟨l,a,cl,fun _ m => sub _ ((cap _).mp m).1,len,fun _ m =>
    (read _ ((cap _).mp m).2).trans ((hit _).mp ((cap _).mp m).1).2.symm⟩

end
end IU11121.Spectra.FreshRows
