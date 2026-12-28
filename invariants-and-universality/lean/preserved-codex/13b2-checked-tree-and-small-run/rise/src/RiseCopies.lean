import RiseEmbed
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}

def Copies (V : ZFCModel.{0}) (e Q E N R : V.obj) :=
  ∀ p v S, V.mem p Q → Kid V N v → Belongs V E p v N →
    (∀ z, V.mem z S → Kid V N z) → (∀ z z', V.mem z S → V.mem z' S → z = z') →
    ∃ w, Decor V e v S w ∧ V.atPair N w p ∧ SyntaxAll.test V E R p w v

theorem kid_stage (m : Universe V k χ H) (h : Pool V φ₀ P E o z H N)
    (b : Kid V N v) : V.mem v H := by
  obtain ⟨u,t,i,j,l⟩ := b
  obtain ⟨_,q,_,r⟩ := (h.2 _).mp i
  exact m.transitive _ (m.transitive _ (m.transitive _ q _ r) _ j) _ l

theorem clones [Countable V.obj] (M : Presentation O)
    (d : Describes Condition φ₀) (e : Describes SyntaxAll.Graph ψ₀)
    (ord : V.Ordinal a) (st : RankStage V a H)
    (m : Pool V φ₀ M.carrier M.edges V.omega V.empty H N)
    (l : Pool V ψ₀ M.carrier M.edges V.omega V.empty Y R) :
    Copies V V.empty M.carrier M.edges N R := by
  intro p v S i j b s uniq
  have hp := (M.valid _).mp i
  obtain ⟨G,g,_⟩ := generate O hp
  obtain ⟨A⟩ := stock_exists (extension M g)
  obtain ⟨B⟩ := triple_presentation A
  have b' := b
  obtain ⟨x,⟨t,h,x₀⟩,_⟩ := b'
  obtain ⟨y,hy,r,q⟩ := (m.2 _).mp x₀
  obtain ⟨k,χ,u⟩ := large_pool M g ord st hy A B (value_single M g d r A B)
  have sy := r
  obtain ⟨_,_,_,_,mix₀⟩ := sy
  obtain ⟨K,z,c⟩ := cone_set M u mix₀ hy q ((M.edge _ _).mp h)
  have sm : V.mem S H := by
    apply closed_small u (fun _ i => kid_stage u m (s _ i))
    exact ZFCModel.trans (split_count (i := V.empty) (fun _ _ x y _ => uniq _ _ x y)) (sub_bound (infinite_sub u.infinite))
  obtain ⟨w,f,w₀⟩ := decorate u (kid_stage u m j) sm
  have a₁ {G} (h : Generic O G) (t : p ∈ G) : h.mem (h.name v) (h.name N) :=
    (satisfaction M h (.mem 0 1) (push v (V.env N))).mpr ⟨_,t,b⟩
  obtain ⟨_,p₀,p₁,p₂⟩ := graft M u d r hy f z c hp (by
    intro G h ph
    obtain ⟨U⟩ := stock_exists (extension M h)
    obtain ⟨T,t',_⟩ := pair_pool M M h d e m l U
    rw [marked_value M h w₀,value_single M h d r U T,←t']
    exact a₁ h ph)
  refine ⟨_,w₀,(m.2 _).mpr ⟨_,p₀,p₁,p₂⟩,(interpret_iff M _ _ hp).mpr ?_⟩
  apply forced_not _ _ hp
  intro G h ph
  obtain ⟨U⟩ := stock_exists (extension M h)
  obtain ⟨T,t',r'⟩ := pair_pool M M h d e m l U
  apply (holds_entry (extension M h).toSets (h.name ∘ Arg V R w v)
    (extension M h).laws 0 1 2).mpr
  change (extension M h).atPair (h.name R) (h.name w) (h.name v)
  rw [r',marked_value M h w₀]
  have hv := a₁ h ph
  rw [t'] at hv
  exact (T.edge _ _).mpr (self ((T.valid _).mp hv))

end IU13B2.Dyadic.InternalTree.Rise
