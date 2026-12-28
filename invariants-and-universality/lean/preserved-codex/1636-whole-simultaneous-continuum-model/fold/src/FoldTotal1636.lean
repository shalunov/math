import FoldGenerate1636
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
namespace Fold
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Cyclic
open IU16410 (FiniteSet)
open IU16410.Construct (sep sep_df sep_iff)
variable {P' : Presentation V X} {g h : V.obj}
open Exponents
variable {G H D' : GroupCode V} {C' : Cube G I}
variable {x' y' : Point G} {Q' : Presentation V I}
variable {u' v' : V.obj → Point G}
variable {P'' : Presentation V G.carrier}
variable {B' : Sparse.Sum G I}

variable (B' : Sparse.Sum G I)

def Acc (x : Point B'.H) (y : Point G) :=
  ∃ f, Part B' (support V I G.id x.v) f ∧ ev B' f x = y

theorem accD : Formula (Acc B') := by
  intro _ _ _ _ u v
  apply DP.some
  exact (partD _ (supportD _ _ _ u.val.up) (DF.here _)).both
    (IU16410.DP.eqG (evD _ (DF.here _) u.up) v.up)

theorem sum_eq {x : Point B'.H} {y : Point G} (h : Acc B' x y)
    (m : Part B' S f) (b : bounded B' S x) : y = ev B' f x := by
  obtain ⟨k,p,rfl⟩ := h
  exact agree B' (q:=arrow B' p) (r:=arrow B' m)
    (fun _ a t => (p.2 _ a t).trans (m.2 _ (b _ a) t).symm)
    (B'.bound x) x (fun _ a => a)

theorem sum_plane (u : Abelian G) : Plane (Acc B') := by
  have live (x : Point B'.H) : ∃ y, Acc B' x y := by
    obtain ⟨f,h⟩ := viable _ u (bound_sub B' x) (B'.bound x)
    exact ⟨_,_,h,rfl⟩
  have unique (x : Point B'.H) (y : Point G)
      (p : ∀ f, Part B' (support V I G.id x.v) f → ev B' f x = y) : Acc B' x y := by
    obtain ⟨z,w⟩ := live x
    obtain ⟨f,k,rfl⟩ := w
    exact ⟨_,k,p _ k⟩
  refine ⟨unique _ _ (fun _ h => (arrow B' h).one),?_,?_⟩
  · intro x y z w a b
    let S := join V (support V I G.id x.v) (support V I G.id z.v)
    have k : V.sub S I := fun _ q => ((join_iff _ _ _ _).mp q).elim (bound_sub B' x _) (bound_sub B' z _)
    obtain ⟨f,h⟩ := viable B' u k (finite_union (B'.bound x) (B'.bound z))
    obtain ⟨r,v⟩ := live (x*z)
    have l : bounded B' S (x*z) := by
      intro i g
      obtain ⟨p,n⟩ := support_iff.mp g
      apply (join_iff _ _ _ _).mpr
      by_contra! e
      have j := (B'.nonzero p _).mp n
      rw [B'.times p,ext _ _ (fun _ h => h) p e.1,ext _ _ (fun _ h => h) p e.2,one_mul] at j
      exact j rfl
    rw [sum_eq _ a h (inc_left _ _ _),sum_eq _ b h (inc_right _ _ _),←h.1,←sum_eq _ v h l]
    exact v
  intro x y h
  obtain ⟨r,v⟩ := live x⁻¹
  obtain ⟨f,m⟩ := viable B' u (bound_sub _ x) (B'.bound x)
  have l : bounded B' (support V I G.id x.v) x⁻¹ := by
    intro i g
    obtain ⟨p,n⟩ := support_iff.mp g
    by_contra e
    exact (B'.nonzero p _).mp n (by rw [B'.inverse p,ext _ _ (fun _ h => h) p e,inv_one])
  have z : r = y⁻¹ := (sum_eq _ v m l).trans (((arrow B' m).inverse x).trans
    (congrArg Inv.inv (sum_eq _ h m (fun _ h => h)).symm))
  exact z ▸ v
end Fold
end Interval
end IU1636.Relative
