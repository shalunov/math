import IU1772SuccessorSplit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Successor
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def via (P Q : InternalForcing M) (F : ZFSet.{u}) (G : Set Q.Conditions) : Set P.Conditions :=
  {p | ∃ q ∈ G, pair p.val q.val ∈ F}

theorem via_generic (W : Space M) (P Q : InternalForcing M) (fm : F ∈ M)
    (left : ∀ p : P.Conditions, ∃ q : Q.Conditions, pair p.val q.val ∈ F)
    (right : ∀ q : Q.Conditions, ∃ p : P.Conditions, pair p.val q.val ∈ F)
    (ord : ∀ {a b : P.Conditions} {x y : Q.Conditions},
      pair a.val x.val ∈ F → pair b.val y.val ∈ F → (P.le a b ↔ Q.le x y))
    {G : Set Q.Conditions} (gen : Generic Q G) : Generic P (via P Q F G) := by
  constructor
  · obtain ⟨x,h⟩ := gen.nonempty
    obtain ⟨p,k⟩ := right x
    exact ⟨p,_,h,k⟩
  · rintro p q ⟨x,hx,s⟩ ⟨y,hy,t⟩
    obtain ⟨z,hz,l,k⟩ := gen.directed hx hy
    obtain ⟨r,m⟩ := right z
    exact ⟨r,⟨z,hz,m⟩,(ord m s).mpr l,(ord m t).mpr k⟩
  · rintro p q ⟨x,hx,s⟩ le
    obtain ⟨y,h⟩ := left q
    exact ⟨y,gen.upward hx ((ord s h).mp le),h⟩
  intro D dm sub den
  have v := two dm fm
  obtain ⟨A,am,k⟩ := select W Q.carrier_mem v
    (Test.someIn W (parameter v 0) (Test.edge W Slot.new input.up (parameter v 1).up))
  have dense (q : Q.Conditions) : ∃ r, Q.le r q ∧ r.val ∈ A := by
    obtain ⟨p,h⟩ := right q
    obtain ⟨u,l,d⟩ := den p
    obtain ⟨r,m⟩ := left u
    exact ⟨r,(ord m h).mp l,(k _).mpr ⟨r.property,u.val,d,m⟩⟩
  obtain ⟨r,w,m⟩ := gen.meets am (fun _ q => ((k _).mp q).1) dense
  obtain ⟨p,l,u⟩ := ((k _).mp m).2
  exact ⟨⟨p,sub l⟩,⟨_,w,u⟩,l⟩

def Flatten (M p q : ZFSet.{u}) :=
  split M p fun x g => split M x fun a f => q = pair a (f ∪ g)

def flat (M X Y : ZFSet.{u}) := pairSep (Flatten M) X Y

section
variable {α : Type (u+1)} {ctx : Env M α}
variable {a b c d e f g h i j k l o p q r s t w x y z : α → ZFSet.{u}}
variable (W : Space M)
include W
def flatTest (hp : Slot ctx p) (hq : Slot ctx q) :
    Test ctx (fun v => Flatten M (p v) (q v)) := by
  refine splitTest W hp (fun v x g => split M x fun a f => q v = pair a (f ∪ g)) ?_
  refine splitTest W (ctx := ctx.more.more) Slot.new.up
    (fun v a f => q v.2.2 = pair a (f ∪ v.1)) ?_
  apply ((unionTest W Slot.new Slot.new.up Slot.new.up.up.up).and
    (Test.pairIs W Slot.new.up.up Slot.new hq.up.up.up.up.up)).ex.iff_of
  intro v m
  exact ⟨fun ⟨u,_,e,k⟩ => by dsimp only at e k; subst u; exact k,
    fun k => ⟨_,W.union m.1 m.2.2.1,rfl,k⟩⟩
end

theorem flat_mem (W : Space M) (xm : X ∈ M) (ym : Y ∈ M) : flat M X Y ∈ M :=
  relation W xm ym (two xm ym) _ (flatTest W Slot.new.up Slot.new)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Successor
end
