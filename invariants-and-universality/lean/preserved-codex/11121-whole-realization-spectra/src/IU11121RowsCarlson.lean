import IU11121RowsHitOutside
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


variable {i₁ b₁ μ₁ p₁ d₁ ρ₁ F₁ X' Y' : W.obj}
variable (R : RandomOver V W V.omegaTwo)

theorem carlson_graph (prep : Prepared R) (gch : V.GCH)
    (one : R.old V.omegaOne = W.omegaOne) (two : R.old V.omegaTwo = W.omegaTwo)
    (rich : RichPair R i₁ b₁ μ₁ p₁ d₁ ρ₁ X' Y') (mf : W.Map F₁ i₁ i₁) :
    ∃ ν, Graph W.toSets i₁ b₁ i₁ p₁ d₁ μ₁ F₁ ν := by
  by_contra none
  obtain ⟨s,block⟩ := no_law_test rich.1 mf none
  obtain ⟨_,_,j,x,b,c,f,g,H,l,i,B,μ,t,D,z,ρ,U',_,_,P₀,P,pt,ps,law,arr,rp⟩ := rich.2.1
  obtain ⟨_,x₁,b₀,c₁,f₁,g₁,l₁,Q,rank,unit,_,out,_⟩ := rp
  obtain ⟨L,li,smL⟩ := lists V
  have en : IU11122.Enumerated V L := onto_of_small smL ⟨_,(li _).mpr (finite_zero V V.omega)⟩
  obtain ⟨X,xt,smX⟩ := triples V
  obtain ⟨K,kl⟩ := V.cartesian L L
  obtain ⟨C,prod⟩ := V.cartesian X K
  have cw : V.InfiniteCard V.omega := ⟨V.omega_card,.inl rfl⟩
  have smC := prod_size cw prod smX (prod_size cw kl smL smL)
  obtain ⟨d,md,low,all⟩ := synchronized_bounds R P₀ P ps law arr prep.2.2.1 gch one two
    rich.1 Q rank unit mf block en smC
  obtain ⟨m,mm,free,hit⟩ := hit_outside R rich block.1 block.2.1 md
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ip⟩ := ps
  have sq := ip.1
  obtain ⟨mh,ih⟩ := pt.1.2.1 _ mm
  have col := pt.2.1 _ mm
  have off : OffRows V j (V.app H m) d := by
    intro a ma r n mr eq
    rw [col _ ma] at eq
    exact free ((ordered_inj (M := V) eq).1.symm ▸ mr)
  have image := mf.2 _ (out.1.2 _ ((lift_mem R _ _).mpr mm)).1
  obtain ⟨ct,ne,le⟩ := (unit _).mp image.1
  obtain ⟨Z,mZ,val⟩ := rank_point Q rank ct ne le.1
  have ord := V.laws.omegaTwo_spec.1.1
  obtain ⟨A,E,u,q,mA,mE,mu,perm,mq,iq,fresh,fixed,read⟩ :=
    route_path R (Z' := Z) P₀ prep.1.2.1 arr li xt kl prod sq mh ih off (ord.1 _ md)
      low (ord_mem ord md)
  obtain ⟨M,N,ax,ay,_⟩ := lens_rank_pair R P₀ arr sq mq iq Q rank unit
  have eq := align_first R out mm col sq fixed ax
  have dx := (axis_drive R arr sq mq ((two_iff V.laws _).mpr (.inl rfl)) ax.1.1).mpr ax.2
  have dy := (axis_drive R arr sq mq ((two_iff V.laws _).mpr (.inr rfl)) ay.1.1).mpr ay.2
  rw [lift_empty] at dx
  rw [carry_one] at dy
  obtain ⟨_,ml⟩ := rank.1
  have mX := (Q.alg.1 _).mpr ax.1.1
  have mY := (Q.alg.1 _).mpr ay.1.1
  exact all A E u mA mE mu perm q mq iq fresh ⟨M,N,Z,_,_,mX,mY,mZ,dx,dy,
    eq.symm ▸ (ml.2 _ mX).2,hit,val ▸ (ml.2 _ mZ).2,image.2,read M N ax ay⟩

theorem carlson_extensions (prep : Prepared R) (gch : V.GCH)
    (one : R.old V.omegaOne = W.omegaOne) (two : R.old V.omegaTwo = W.omegaTwo)
    (rich : RichPair R i₁ b₁ μ₁ p₁ d₁ ρ₁ X' Y') :
    AllExtensions W.toSets i₁ b₁ μ₁ :=
  extension_by_graph rich.1.1 rich.1.2.1 (fun _ m => carlson_graph R prep gch one two rich m)

end
end IU11121.Spectra.FreshRows
