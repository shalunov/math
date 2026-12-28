import ProfilesRestriction1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Profiles
open IU16410 (Sets GroupCode Point DG)
open scoped Classical commutatorElement
open Cyclic Cosets Exponents Stitch
open Records (Operator Internal)
open Labelled (Tags Decoder tags_low)
variable {G H D' Z' : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {x' y' z' : Point G} {a' b' : Point H} {i' j' : V.N}
variable {s' : Cosets.Layer G} {t' : Cosets.Layer H}
variable {c' : Character s'.K D'} {d' : Character t'.K D'}
variable {δ : V.obj → V.obj → V.obj}
variable {N' : GroupCode V} {s'' : Cosets.Layer Z'} {d'' : Character s''.K D'}
variable {m' : SortKind}
namespace Cut
variable {B' : Point H → Prop} (r' : Restriction B' Z') (low : Included t'.K B')

include r' in
theorem widen (a : V.Map f X Z'.carrier) : V.Map f X H.carrier :=
  ⟨a.1,fun x h => ⟨r'.sub _ (a.2 x h).1,(a.2 x h).2⟩⟩

theorem equation (l : V.obj) (x y : V.obj) (a : V.mem x Z'.carrier) (b : V.mem y Z'.carrier) :
    m'.op (layer r' low) l x y = m'.op t' l x y := by
  let u : Point Z' := ⟨x,a⟩
  let v : Point Z' := ⟨y,b⟩
  have g := m'.natural (layer r' low) t' r'.toArrow (prod r' low) l u v
  have h := congrArg Point.v g
  rw [r'.inc,←m'.at_point,←m'.at_point,r'.inc,r'.inc] at h
  exact h

theorem models (h : m'.Models t' L E) : m'.Models (layer r' low) L E := by
  intro n p i j e q u v w f a b
  refine h _ _ _ _ e q u v _ _ (widen r' a) ⟨widen r' b.1,?_⟩
  have unit_eq : Z'.id = H.id := (r'.inc 1).symm.trans (congrArg Point.v r'.toArrow.one)
  intro k hk
  rcases b.2 k hk with ⟨s,g⟩|⟨j,y,s,g⟩|⟨l,x,y,t,j,r,s,g⟩
  · exact .inl ⟨s,g.trans unit_eq⟩
  · exact .inr (.inl ⟨j,y,s,g⟩)
  have x' := V.omega_ord.2.1 _ q.1 _ hk _ j
  have y' := V.omega_ord.2.1 _ q.1 _ hk _ r
  exact .inr (.inr ⟨l,x,y,t,j,r,s,g.trans (equation r' low _ _ _ (ev_mem b.1 x') (ev_mem b.1 y'))⟩)
end Cut
end Profiles
end Interval
end IU1636.Relative
