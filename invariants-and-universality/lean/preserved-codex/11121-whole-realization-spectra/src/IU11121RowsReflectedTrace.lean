import IU11121RowsGraphTail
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
variable {Y₁ b₁ c₁ g₁ μ₁ f₁ : W.obj} {Y₂ b₂ c₂ g₂ μ₂ X₂ p₂ q₂ H₂ : W'.obj}

theorem BaseChange.axis (bc : BaseChange V W ι) {Y' X' v' p' : W.obj}
    (sy : Space V V.omega Y) (sy' : Space W W.omega Y')
    (sq : ProdSet V.toSets V.two V.omega K) (mv : V.mem v V.two)
    (ax : Axis V K X Y v p) (ax' : Axis W (ι K) X' Y' v' p') (ev : ι v = v')
    (sx : Space V K X) (mw : V.mem w X) (mw' : W.mem (ι w) X') :
    W.app p' (ι w) = ι (V.app p w) := by
  apply W.map_ext (axis_is_stream sy' ax' mw') (bc.stream (axis_is_stream sy ax mw))
  intro i mi
  obtain ⟨t,mt,rfl⟩ := bc.naturals mi
  rw [axis_slot ax' mw' ((bc.nat _).mpr mt),← ev,← bc.ordered,
    bc.app ((sx _).mp mw) ((prod_mem sq).mpr ⟨mv,mt⟩),
    bc.app (axis_is_stream sy ax mw) mt,axis_slot ax mw mt]

theorem BaseChange.square (bc : BaseChange V W ι)
    (sq : ProdSet V.toSets V.two V.omega K) (sq' : ProdSet W.toSets W.two W.omega A₁) :
    ι K = A₁ := by
  apply W.laws.ext
  intro z
  rw [bc.members,sq']
  constructor
  · rintro ⟨w,mw,rfl⟩
    obtain ⟨u,n,mu,mn,rfl⟩ := (sq _).mp mw
    exact ⟨_,_,bc.two ▸ (bc.mem _ _).mpr mu,(bc.nat _).mpr mn,bc.ordered _ _⟩
  rintro ⟨u,n,mu,mn,rfl⟩
  rw [← bc.two] at mu
  obtain ⟨v,mv,rfl⟩ := (bc.members _ _).mp mu
  obtain ⟨i,mi,rfl⟩ := bc.naturals mn
  exact ⟨_,(prod_mem sq).mpr ⟨mv,mi⟩,bc.ordered _ _⟩

theorem reflected_trace {K₂ : W'.obj} (std : StandardApp W) (st' : StandardApp W')
    (bc : BaseChange V W ι) (bs : BaseChange W W' σ₁)
    (sq : ProdSet V.toSets V.two V.omega K) (sx : Space V K X) (sy : Space V V.omega Y)
    (left : Axis V K X Y V.empty p) (right : Axis V K X Y V.one q)
    (mid : Data W W.omega Y₁ b₁ c₁ g₁ μ₁)
    (portable : PortableGraph W f₁) (hit : OldGraph V W ι X b μ p q b₁ μ₁ f₁)
    (tail : CarriesFull W W' σ₁ W.omega)
    (sq' : ProdSet W'.toSets W'.two W'.omega K₂) (sx' : Space W' K₂ X₂)
    (out : Data W' W'.omega Y₂ b₂ c₂ g₂ μ₂)
    (left' : Axis W' K₂ X₂ Y₂ W'.empty p₂) (right' : Axis W' K₂ X₂ Y₂ W'.one q₂)
    (sub : V.sub H X) (full : MeetsPositive V b μ H)
    (part : ∀ w, V.mem w H → W'.mem (σ₁ (ι w)) H₂) :
    ∃ f, Meas W'.toSets Y₂ b₂ Y₂ b₂ f ∧
      ∀ B, IU11121.Positive W'.toSets b₂ μ₂ B →
        ∃ w, W'.mem w H₂ ∧ W'.mem (W'.app p₂ w) B ∧ W'.app q₂ w = W'.app f (W'.app p₂ w) := by
  have mp : V.Map p X Y := by obtain ⟨_,l,_⟩ := left;exact l.mp
  have mq : V.Map q X Y := by obtain ⟨_,l,_⟩ := right;exact l.mp
  obtain ⟨f,mf,read⟩ := graph_tail std st' bc bs sy mp mq mid portable hit tail out
  have be := bc.comp bs
  have e := be.square sq sq'
  subst K₂
  refine ⟨f,mf,?_⟩
  intro B pos
  obtain ⟨w,mw,ma,eq⟩ := read _ sub full _ pos
  have z := sub _ mw
  have w' := (sx' _).mpr (be.bits ((sx _).mp z))
  refine ⟨_,part _ mw,?_,?_⟩
  · exact (be.axis sy out.alg.1 sq ((two_iff V.laws _).mpr (.inl rfl))
      left left' be.empty sx z w').symm ▸ ma
  have eo : (σ₁ ∘ ι) V.one = W'.one := by
    change (σ₁ ∘ ι) (V.succ V.empty) = W'.succ W'.empty
    rw [be.succ,be.empty]
  exact (be.axis sy out.alg.1 sq ((two_iff V.laws _).mpr (.inr rfl))
    right right' eo sx z w').trans (eq.symm.trans (congrArg _
      (be.axis sy out.alg.1 sq ((two_iff V.laws _).mpr (.inl rfl)) left left' be.empty sx z w').symm))

end
end IU11121.Spectra.FreshRows
