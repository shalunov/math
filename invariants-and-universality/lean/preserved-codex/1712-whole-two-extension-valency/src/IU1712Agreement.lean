import IU1712Resources
/-! Compare independently computed internal power sizes. Only intrinsic successors occur in this argument. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2800000
noncomputable section
universe u
namespace IU1712.Stock
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code IU1712.Join
open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
open scoped Classical
variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  {J I : Type u} {K L X Y : ZFSet.{u}} {r v : Cardinal.{u}} {l : Levels r} {m : Arrow}
local notation "Alg" => PosetRO P
local notation "Vtx" => DeltaCount.Stage r
local notation "Matrix" => BooleanSimpleGraph Alg Vtx
local notation "Base" => ord r.ord
local notation "lab" => atOrd r.ord
local notation "Ext" => extension S.forcing G
local notation "Raw" => Relative.Code S.forcing
local notation "pc" => S.code.carrier
local notation "pt" => S.code.tag
variable (b : GroundZF S.M) (ac : OrdinalChoice S.M) (g : Generic S.forcing G)

variable {M N D V R T Z : ZFSet.{u}}

theorem sameNext (e : Next N R T) (f : Next N R Z) : T = Z := by
  have le : T.rank ≤ Z.rank := le_of_not_gt fun h =>
    e.2.2 _ (ordinal_lt f.2.1.1 e.2.1.1 h) ⟨f.1,f.2.1⟩
  have ge : Z.rank ≤ T.rank := le_of_not_gt fun h =>
    f.2.2 _ (ordinal_lt e.2.1.1 f.2.1.1 h) ⟨e.1,e.2.1⟩
  exact ZFSet.ext fun _ => ⟨fun h => ordinalSub e.2.1.1 f.2.1.1 le h,
    fun h => ordinalSub f.2.1.1 e.2.1.1 ge h⟩

theorem powerBelow (U : Space N) (ht : T ∈ N) (hz : Z ∈ N)
    (p : PowerSize N R T) (q : PowerSize N R Z) : Below N T Z := by
  obtain ⟨A,ha,a,ae⟩ := p
  obtain ⟨B,hb,c,be⟩ := q
  have eq : A = B := ZFSet.ext fun x => ⟨fun h =>
    (c x (U.down ha h)).mpr ((a _ (U.down ha h)).mp h),
    fun h => (a x (U.down hb h)).mpr ((c _ (U.down hb h)).mp h)⟩
  subst B
  obtain ⟨F,hf,f,_⟩ := be
  exact chain U ht ha hz (EqualSize.reverse U ha ht ae) ⟨_,hf,f⟩

theorem samePower (U : Space N) (ht : T ∈ N) (hz : Z ∈ N)
    (a : Initial N T) (c : Initial N Z) (p : PowerSize N R T) (q : PowerSize N R Z) : T = Z := by
  have le : T.rank ≤ Z.rank := le_of_not_gt fun h =>
    a.2 _ (ordinal_lt c.1 a.1 h) (powerBelow U ht hz p q)
  have ge : Z.rank ≤ T.rank := le_of_not_gt fun h =>
    c.2 _ (ordinal_lt a.1 c.1 h) (powerBelow U hz ht q p)
  exact ZFSet.ext fun _ => ⟨fun h => ordinalSub a.1 c.1 le h,fun h => ordinalSub c.1 a.1 ge h⟩

theorem failsAt (U : Space N) (ht : T ∈ N) (hz : Z ∈ N)
    (e : Next N R T) (f : Next N T Z) (p : PowerSize N R Z) : ¬ GCHAt N R := by
  rintro ⟨Y,_,a,d⟩
  obtain rfl := sameNext e a
  exact f.2.1.2 _ f.1 (powerBelow U hz ht p d)

theorem cofinalBreaks (U : Space N) (h : Scale N D L V)
    (inf : ¬ FiniteOrdinal D)
    (powers : ∀ x ∈ L, RangeAt D V x → ∃ y ∈ N, ∃ z ∈ N,
      Next N x y ∧ Next N y z ∧ PowerSize N x z) :
    ∀ t ∈ L, ∃ x ∈ L, t ∈ x ∧ Relative.Infinite N x ∧ ¬ GCHAt N x := by
  intro t ht
  obtain ⟨i,hi,x,hx,ix,tx⟩ := h.1.2.2 _ ht
  obtain ⟨dx,reg⟩ := h.1.2.1 i hi x hx ix
  obtain ⟨y,hy,z,hz,e,f,p⟩ := powers _ hx ⟨i,hi,ix⟩
  refine ⟨x,hx,tx,⟨reg.1,?_⟩,failsAt U hy hz e f p⟩
  intro k
  obtain ⟨a,rfl⟩ := asNat k
  obtain ⟨j,rfl⟩ := indexOf dx
  exact inf (vonFin j.val)

end IU1712.Stock
end
