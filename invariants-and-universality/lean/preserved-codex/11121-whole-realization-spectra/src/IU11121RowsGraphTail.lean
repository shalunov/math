import IU11121RowsSingleGraph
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

variable {σ₁ : W.obj → W'.obj}
variable {Y₁ b₁ c₁ g₁ μ₁ f₁ : W.obj} {Y₂ b₂ c₂ g₂ μ₂ : W'.obj}

theorem BaseChange.comp (bc : BaseChange V W ι) (bs : BaseChange W W' σ₁) :
    BaseChange V W' (σ₁ ∘ ι) := by
  refine ⟨bs.inject.comp bc.inject,?_,(congrArg σ₁ bc.omega).trans bs.omega,fun x y =>
    (congrArg σ₁ (bc.ordered x y)).trans (bs.ordered _ _)⟩
  intro a z
  rw [Function.comp_apply,bs.members]
  constructor
  · rintro ⟨w,mw,e⟩
    obtain ⟨x,mx,rfl⟩ := (bc.members _ _).mp mw
    exact ⟨_,mx,e⟩
  rintro ⟨x,mx,e⟩
  exact ⟨_,(bc.mem _ _).mpr mx,e⟩

theorem CarriesFull.comp (bc : BaseChange V W ι) (fst : CarriesFull V W ι J)
    (snd : CarriesFull W W' σ₁ (ι J)) : CarriesFull V W' (σ₁ ∘ ι) J := by
  intro X b c g μ law H full X' B C G ν out A pos
  obtain ⟨Y,D₀,E,F,ρ,mid⟩ := Data.for_bits W (ι J)
  have old : MeetsPositive W D₀ ρ (ι H) := by
    intro S ps
    obtain ⟨u,_,m,hit⟩ := fst _ _ _ _ _ law H full _ _ _ _ _ mid _ ps
    exact ⟨_,hit,(bc.mem _ _).mpr m⟩
  obtain ⟨u,mu,mh,m⟩ := snd _ _ _ _ _ mid _ old _ _ _ _ _ out _ pos
  obtain ⟨w,mw,rfl⟩ := (bc.members _ _).mp mh
  exact ⟨w, (law.alg.1 _).mpr (bc.down_map (by rw [bc.two]; exact (mid.alg.1 _).mp mu)),mw,m⟩

theorem trace_points (std : StandardApp W) (bc : BaseChange V W ι)
    (sy : Space V V.omega Y) (mp : V.Map p X Y) (mq : V.Map q X Y)
    (mid : Data W W.omega Y₁ b₁ c₁ g₁ μ₁)
    (hit : OldGraph V W ι X b μ p q b₁ μ₁ f₁)
    (hx : V.sub H X) (full : MeetsPositive V b μ H) :
    ∃ T, MeetsPositive W b₁ μ₁ T ∧ ∀ z, W.mem z T →
      ∃ w, V.mem w H ∧ z = ι (V.app p w) ∧ W.app f₁ z = ι (V.app q w) := by
  obtain ⟨T,rd⟩ := W.cut Y₁ (push (ι H) (push (ι p) (push f₁ (W.env (ι q)))))
    (fun z => ∃ w, W.mem w (z 1) ∧ z 0 = W.app (z 2) w ∧ W.app (z 3) (z 0) = W.app (z 4) w)
    (by solveTree11121 std)
  refine ⟨T,?_,?_⟩
  · intro B pos
    obtain ⟨w,mw,ma,e⟩ := hit _ hx full _ pos
    have mx := hx _ mw
    have y := (mid.alg.1 _).mpr (bc.stream ((sy _).mp (mp.2 _ mx).1))
    exact ⟨_,ma,(rd _).mpr ⟨y,_,(bc.mem _ _).mpr mw,(bc.app mp mx).symm,
      e.trans (bc.app mq mx).symm⟩⟩
  intro z mz
  obtain ⟨_,u,mu,v,k⟩ := (rd _).mp mz
  obtain ⟨w,mw,rfl⟩ := (bc.members H u).mp mu
  exact ⟨w,mw,v.trans (bc.app mp (hx _ mw)),k.trans (bc.app mq (hx _ mw))⟩

theorem graph_tail (std : StandardApp W) (st' : StandardApp W')
    (bc : BaseChange V W ι) (bs : BaseChange W W' σ₁)
    (sy : Space V V.omega Y) (mp : V.Map p X Y) (mq : V.Map q X Y)
    (mid : Data W W.omega Y₁ b₁ c₁ g₁ μ₁)
    (portable : PortableGraph W f₁)
    (hit : OldGraph V W ι X b μ p q b₁ μ₁ f₁)
    (tail : CarriesFull W W' σ₁ W.omega)
    (out : Data W' W'.omega Y₂ b₂ c₂ g₂ μ₂) :
    ∃ f, Meas W'.toSets Y₂ b₂ Y₂ b₂ f ∧ OldGraph V W' (σ₁ ∘ ι) X b μ p q b₂ μ₂ f := by
  obtain ⟨f,mf,read⟩ := portable W' σ₁ bs st' _ _ _ _ _ out
  refine ⟨f,mf,?_⟩
  intro H hx full B pos
  obtain ⟨T,pt,ev⟩ := trace_points std bc sy mp mq mid hit hx full
  have out' : Data W' (σ₁ W.omega) Y₂ b₂ c₂ g₂ μ₂ := by rw [bs.omega];exact out
  obtain ⟨z,mz,mt,mb⟩ := tail _ _ _ _ _ mid _ pt _ _ _ _ _ out' _ pos
  obtain ⟨w,mw,rfl,e⟩ := ev _ mt
  exact ⟨w,mw,mb,(read _ ((mid.alg.1 _).mp mz)).trans (congrArg σ₁ e)⟩

end
end IU11121.Spectra.FreshRows
