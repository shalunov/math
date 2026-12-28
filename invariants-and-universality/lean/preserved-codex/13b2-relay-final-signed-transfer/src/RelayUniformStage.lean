import RelayFollowCone
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

def realizedAt (V : ZFCModel.{0}) (A U f Q R L p : V.obj)
    (I : Set V.obj) (e : Inclusion V E) (J : Set V.obj) :=
  followsAt V A U f Q R L p (pullLocal V A f I) J ∧
  segment V (ownFilter V A f J) (V.app f Q) = I ∧
  ∃ Z, Visible e Z (ownFilter V A f J)

theorem Reindex.uniform_stage [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q R a) (m : Mounted s N₀ Y₀ U₀ S₀) (a₀ : V.mem a A)
    {d : Cross.Stage V P L T D₀ X Y (V.app f a)} {N' K' J' C' : V.obj}
    (o : Mounted d N' K' J' C') (b₀ : V.mem b X)
    (p₀ : V.mem p A) (p₁ : V.mem p R) (pr : Bank13B2.Prefix V p a x)
    (r : recordsBefore d.site U f Q L τ b x) :
    ∃ q i, V.mem q Y ∧ Bank13B2.Prefix V q (V.app f a) b ∧ V.atPair q (V.app f a) i ∧
      ∀ {G}, ∀ g : Generic (internalOrder d.it.orderOn) G, q ∈ G →
      ∀ I, LocalFilter V (V.app f Q) (V.app f L) U I →
        Visible (checkInclusion d.site (d.before g)) ((d.before g).name τ) I →
      ∀ W : Stock (d.world g),
      let J := raisedFilter V A R L a (pullLocal V A f I) (d.world g)
        (localValue (checkInclusion d.site (d.before g)) ((d.before g).name τ) f) (d.active g W)
      realizedAt V A U f Q R L p I
        (checkInclusion (Cross.graph (cut_order d.it.orderOn d.right))
          (d.after g)) J := by
  obtain ⟨_,t⟩ := targets_exist V A R L p
  obtain ⟨i,c,k⟩ := w.one_name sys s m a₀ o b₀ p₀ p₁ pr r t
  obtain ⟨z,y,l,b',n⟩ := append_value d.it d.here ((d.left _).mp b₀).1 ((d.left _).mp b₀).2 c
  have z₀ := (d.right _).mpr ⟨y,l⟩
  refine ⟨z,i,z₀,b',n,?_⟩
  intro G g q' I h v W J
  obtain ⟨M,cn,ck,tb,link,bf,rest⟩ := o.evaluated g W
  obtain ⟨b₁,j⟩ := (link _ _ z₀ b').mp ⟨q',z₀⟩
  have hr := k (d.before g) b₁
  rw [cn,ck] at hr
  have : Countable (d.world g).obj := extension_countable d.site (d.before g)
  have pv := local_view w.pick w.high s a₀ w.prod h v
  have tc := ((cone_correct w.pick.1.c pv.visible t M).mp hr).2 bf (j _ n)
  obtain ⟨l₁,l₂⟩ := w.follows s a₀ h v p₀ p₁ tc
  refine ⟨l₁,l₂,?_⟩
  let M' := Cross.graph (cut_order d.it.orderOn d.right)
  let e := checkInclusion M' (d.after g)
  have eq : alongClosure d g (d.active g W) = segment V G Y := by
    apply maximal_filter (cut_order d.it.orderOn d.right) ((meeting_iff _).mp (along_generic tb bf))
      ((meeting_iff _).mp (d.after g))
    rintro u ⟨y,p,⟨j,⟨pm,n,x,k,pr'⟩,r⟩,l⟩
    have k' := (link _ _ pm pr').mpr ⟨k,fun _ q => Rise.functional d pm n q ▸ r⟩
    exact ((meeting_iff _).mp (d.after g)).weak _ _ k' y l
  have slots : Visible e (filterObj M' (d.after g)) (segment V G Y) := filter_mem M' (d.after g)
  have vis : Visible e (filterObj M' (d.after g)) (alongClosure d g (d.active g W)) := by
    rw [eq]; exact slots
  obtain ⟨u,ue,_,uv⟩ := along_visible tb bf vis
  exact pv.next_visible u e ue uv

end IU13B2.Dyadic.InternalTree.Loom
