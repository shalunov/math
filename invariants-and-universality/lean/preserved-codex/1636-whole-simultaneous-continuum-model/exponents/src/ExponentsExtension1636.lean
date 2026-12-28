import ExponentsChains1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E u w z n m d e : V.obj}
namespace Exponents
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' : Point G} {i' j' k' l' : V.N}
variable {R' S' : Point G → Point H → Prop} {u' v' z' : Point H}
variable {base valid clean : Point G → Point H → Prop}

theorem always : Formula (fun (_ : Point G) (_ : Point H) => True) :=
  fun a _ => (IU16410.DP.eqG a a).congr fun _ => ⟨fun _ => trivial,fun _ => rfl⟩

theorem extend_graph (g : Abelian G) (h : Abelian H) (v : Divisible H)
    (b : Formula base) (p : Plane base) (s : Single base) :
    ∃ f, IU16410.Hom G H f ∧ ∀ x y, base x y → V.ev f x.v = y.v := by
  obtain ⟨R,d,⟨a,w,i,_,_⟩,u⟩ := maximum_graph b always always
    ⟨p,s,fun _ _ t => t,fun _ _ _ => trivial,fun _ _ _ _ _ => trivial⟩
  have all (x : Point G) : Defined R x := by
    obtain ⟨y,e⟩ := a.extend d w v x
    refine ⟨y,u _ (Adjoin.formula d x y) ⟨Adjoin.plane a g h x y,Adjoin.single a e,
      fun _ _ t => Adjoin.le x y (i _ _ t),fun _ _ _ => trivial,fun _ _ _ _ _ => trivial⟩
      (fun _ _ t => Adjoin.le x y t) _ _ (Adjoin.new a x y)⟩
  obtain ⟨f,m,z⟩ := a.total d w all
  refine ⟨f,m,fun x y t => ?_⟩
  exact (point_v m.1 x.mem).symm.trans (congrArg Point.v (a.equal w (z x) (i _ _ t)))

theorem extend_subgroup (g : Abelian G) (h : Abelian H) (v : Divisible H)
    (a : V.sub X G.carrier) (o : V.mem G.id X)
    (l : ∀ x y : Point G, V.mem x.v X → V.mem y.v X → V.mem (x*y).v X)
    (n : ∀ x : Point G, V.mem x.v X → V.mem (x⁻¹).v X)
    (m : V.Map f X H.carrier)
    (k : ∀ x y : Point G, V.mem x.v X → V.mem y.v X →
      point H f (x*y).v = point H f x.v * point H f y.v) :
    ∃ F, IU16410.Hom G H F ∧ ∀ x, V.mem x X → V.ev F x = V.ev f x := by
  let B (x : Point G) (y : Point H) := V.mem x.v X ∧ point H f x.v = y
  have d : Formula B := fun u t => (DP.mem u.val (DF.const _ X)).both
    (IU16410.DP.eqG (DG.read ((DF.const _ f).ev u.val)) t)
  have z : point H f G.id = 1 := by
    have t := k 1 1 o o
    rw [one_mul] at t
    exact (mul_left_cancel (t.symm.trans (mul_one _).symm))
  have b : Plane B := by
    refine ⟨⟨o,z⟩,?_,?_⟩
    · rintro x _ y _ ⟨u,rfl⟩ ⟨t,rfl⟩
      exact ⟨l x y u t,k x y u t⟩
    rintro x _ ⟨u,rfl⟩
    refine ⟨n x u,?_⟩
    apply mul_left_cancel (a:=point H f x.v)
    rw [←k _ _ u (n _ u),mul_inv_cancel,mul_inv_cancel]
    exact z
  obtain ⟨F,p,t⟩ := extend_graph g h v d b (fun _ r => r.2.symm.trans z)
  refine ⟨F,p,fun x e => ?_⟩
  exact (t ⟨x,a _ e⟩ _ ⟨e,rfl⟩).trans (point_v m e)

end Exponents
end Interval
end IU1636.Relative
