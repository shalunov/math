import IU1712Agreement
/-! Strong limit and cofinal GCH failures from the two actual jump rows, without assuming an internal display. -/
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

variable {M N D V R T Z E J₀ C : ZFSet.{u}}

theorem firstBelow (a : Initial N T)
    (o : OrdinalSet Z) (k : Below N T Z) : T.rank ≤ Z.rank :=
  le_of_not_gt fun h => a.2 _ (ordinal_lt o a.1 h) k

theorem powerRecorded (U : Space N) {X T : ZFSet.{u}} (h : PowerSize N X T) :
    ∃ Z, Pow N X Z ∧ Below N Z T := by
  obtain ⟨Z,hz,p,E',he,inj,_⟩ := h
  exact ⟨Z,⟨hz,fun y => ⟨fun e => ⟨U.down hz e,fun _ j => ((p _ (U.down hz e)).mp e) _ j⟩,
    fun e => (p _ e.1).mpr fun _ k => e.2 k⟩⟩,_,he,inj⟩

theorem strongFromJumps (U : Space N) (cards : Cardinals N) (hl : L ∈ N) (o : OrdinalSet L)
    (h : Scale N D L V) (tab : Relative.Table N D L V C T E J₀)
    (powers : ∀ x ∈ L, RangeAt D V x → ∃ y ∈ N, ∃ z ∈ N,
      Next N x y ∧ Next N y z ∧ PowerSize N x z) : StrongLimit N L := by
  intro a ha _
  obtain ⟨i,hi,x,hx,ix,ax⟩ := h.1.2.2 _ ha
  obtain ⟨y,hy,iy⟩ := maps tab.tau.2.1 hi
  obtain ⟨z,hz,iz⟩ := maps tab.eta.2.1 hi
  have xy := (tab.tau.2.2 _ hi _ hx ix _ hy).mp iy
  have yz := (tab.eta.2.2 _ hi _ hy iy _ hz).mp iz
  obtain ⟨s,_,t,_,xs,st,powerZ⟩ := powers _ hx ⟨_,hi,ix⟩
  obtain rfl := sameNext xy xs
  obtain rfl := sameNext yz st
  have aN := U.down hl ha
  have xN := U.down hl hx
  have zN := U.down hl hz
  obtain ⟨A,bk⟩ := U.power aN
  obtain ⟨B,p,bz⟩ := powerRecorded U powerZ
  have ax' := subBelow (diagonal U aN) (show a ⊆ x from fun j hj => (o.sub hx).1 a ax j hj)
  have az := chain U bk.1 p.1 zN (monotonePower U xN bk p ax') bz
  obtain ⟨k,hk,k',eq⟩ := cards _ bk.1
  have le := firstBelow k' yz.2.1.1 (chain U hk bk.1 zN (EqualSize.reverse U bk.1 hk eq) az)
  refine ⟨k,ordinal_lt k'.1 o (le.trans_lt (rank_lt_of_mem hz)),k',A,bk.1,?_,eq⟩
  intro u hu
  rw [bk.2,and_iff_right hu]
  exact ⟨fun t _ e => t e,fun t _ e => t _ e⟩

theorem limitSCH (h : Scale N D L V) (step : ¬ RangeAt D V L → GCHAt N L) : GCHAt N L := by
  apply step
  rintro ⟨i,_,e⟩
  exact ZFSet.mem_irrefl _ (coords h.1.1 e).2

theorem schValue (n : Next N R T) (h : GCHAt N R) : PowerSize N R T := by
  obtain ⟨Y,_,a,d⟩ := h
  exact (sameNext a n) ▸ d

end IU1712.Stock
end
