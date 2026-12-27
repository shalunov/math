import IU11122PatchedOldName

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

/-- One fixed ground domain. At every compatible generic, a genuine
Borel graph on the full extension line agrees with the name on its
checked points. No extension measure assertion is built into this. -/
def BorelOnOld (p τ A : V.obj) :=
  ∀ {G : Set V.obj} (g : Generic (randomOrder V.laws fair.2.2.2.1) G), p ∈ G →
    let M := extension P g
    let chk := check P g
    ∀ S' β', (∀ y, M.mem y S' ↔ SignedCut M y) → Rays M S' β' →
      ∃ F', Meas M.toSets S' β' S' β' F' ∧ M.sub (chk A) S' ∧
        ∀ y, M.mem y (chk A) → M.app F' y = M.app (g.name τ) y

theorem agreement_readback {Ξ : V.obj}
    (hp : Positive V.toSets b μ p) (tot : FullGraphBelow P p τ)
    (hs : ∀ y, V.mem y S ↔ SignedCut V y) (rb : Rays V S β)
    (pr : Probability V.toSets S β ν) (agree : AgreementFor V S β ν)
    (mz : V.Map z k S) (iz : V.InjOn z k)
    (zs : V.sub Ξ S) (null : UniversallyNullOn V S β Ξ)
    (range : ∀ i, V.mem i k → V.mem (V.app z i) Ξ) :
    ∃ A₀, V.sub A₀ S ∧ NoNullHull V β ν A₀ ∧ BorelOnOld fair P p τ A₀ := by
  obtain ⟨w,gt,patch⟩ := patched_old_name P hs tot
  obtain ⟨Q,q,F,M,T,J,A,L,W,B,C,π,R,K,Λ,ρ,N,O,Z,d,α,β₀,E,H,Y,F₀,M₀,
    gc,sc,dec,mZ,_,all⟩ := real_graph_reader fair P hp gt hs mz iz
  obtain rfl := rays_unique rb sc.chart.2.2.2.1
  obtain ⟨g,A₁,cont,sub,pos,matchZ⟩ := agree Z mZ
  obtain ⟨K₂,H₂,e₂,R₂,A₂,t₂,B₂,gr⟩ := ground_ray_recipes hs rb hs rb sc.slots.2.1
    cont.1 (line_local_basis sc.slots.2.1 cont)
  obtain ⟨A₀,Q₀,I,C₀,f,h,U,D,incl,kept,res,rows⟩ :=
    ground_retention gc.2.2.1 sc dec.pairs pr gr.measurable sub pos matchZ zs null range
  have src : V.sub A₀ S := fun i mi => sub i (incl i mi)
  refine ⟨A₀,src,kept,?_⟩
  intro G gen gp
  dsimp only
  intro S₁ β₁ hs₁ rb₁
  obtain ⟨_,Y',b',S',c',reader,array,α',β',E',H',U',F',M',nb,jr,_,dec',rr⟩ := all gen gp
  have eqS := (extension P gen).laws.ext S₁ S' fun y => (hs₁ y).trans (jr.signed y).symm
  subst S₁
  have rb' := dec'.chart.2.2.2.1
  have eqb := rays_unique rb₁ rb'
  subst β₁
  obtain ⟨feed,mfeed,atCode⟩ :=
    named_borel_feed fair P gen sc res rows src nb jr dec' rr
  obtain ⟨_,_,_,_,_,_,_,_,g',ext⟩ := guarded_ray_extension P gen hs rb hs sc.slots.2.1 gr
    jr.signed rb' jr.signed rb'
  obtain ⟨out,mout,outEq⟩ := chain_meas ext.decoder.total mfeed
  obtain ⟨_,_,_,below,_⟩ := patch gen
  refine ⟨out,mout,?_,?_⟩
  · intro y my
    obtain ⟨i,mi,rfl⟩ := (old_members P gen A₀ y).mp my
    exact ext.oldSource i (src i mi)
  intro y my
  obtain ⟨i,mi,rfl⟩ := (old_members P gen A₀ y).mp my
  rw [outEq _ (ext.oldSource i (src i mi)),ext.oldValue i (src i mi),matchZ i (incl i mi),
    atCode i mi,below gp i (src i mi)]

end
end IU11122
