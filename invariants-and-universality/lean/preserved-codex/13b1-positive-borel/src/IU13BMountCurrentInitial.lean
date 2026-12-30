import IU13BMountCurrentWindow
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.RankClock IU13B1.NativeGstar
namespace Current
variable {Clock Γ k i j m β s u v q e Z Y L N α γ b τ φ σ θ χ : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 42000000

theorem Windows.initial {s' f' : M.obj} (clk : GStarBinaryClock M Clock)
    (ws : Windows M Clock M.one M.omega T δ k s f)
    (sm : M.Map s k M.two) (fm : M.Map f k Γ) (jk : M.sub j k)
    (sx : M.Map s' j M.two) (fx : M.Map f' j Γ) (ss : M.sub s' s) (ff : M.sub f' f) :
    Windows M Clock M.one M.omega T δ j s' f' := by
  intro n m nw nj nm mj
  obtain ⟨v,l,r,z,a,x,g,vt,pack,ln,rn,zn,an,xn,gm,vis,sp⟩ :=
    ws n m nw (fun _ h => jk _ (nj _ h)) nm (fun _ h => jk _ (mj _ h))
  refine ⟨_,_,_,_,_,_,_,vt,pack,ln,rn,zn,an,xn,gm,?_,?_⟩
  · have rw₀ q (qj : M.mem q j) : M.atPair s' q M.one ↔ M.atPair s q M.one := by
      refine ⟨fun h => ss _ h,fun h => ?_⟩
      rw [← map_at sm h,map_at sm (ss _ (sx.2 _ qj).2)]
      exact (sx.2 _ qj).2
    intro i hi
    obtain ⟨d,o,di,rfl,l₀,r₀⟩ := vis i hi
    have iw := M.omega_ord.1 _ nw _ hi
    have u := clk.2.2.2.1 i n iw nw hi
    rw [map_at clk.1 nm,map_at clk.1 di] at u
    have dj := mj _ (M.omega_ord.2.1 _ ((pair_domain clk.1 nm).2) _ u _
      ((M.mem_succ _ _).mpr (.inr rfl)))
    exact ⟨d,_,di,rfl,(rw₀ _ dj).trans l₀,(rw₀ _ (mj _ u)).trans r₀⟩
  intro i hi
  obtain ⟨w,wi,d⟩ := sp i hi
  have fx' := (fx.2 _ (nj _ hi)).2
  rw [← map_at fm wi, map_at fm (ff _ fx')] at d
  exact ⟨_,fx',d⟩

theorem Tree.initial {s' t' f' : M.obj} (tree : Tree M Clock T δ Γ S)
    (clk : GStarBinaryClock M Clock) (p : M.mem (M.ordered (M.ordered s t) f) S)
    (sx : M.Map s' j M.two) (tx : M.Map t' j M.omega) (fx : M.Map f' j Γ)
    (ss : M.sub s' s) (_tt : M.sub t' t) (ff : M.sub f' f) (jw : M.mem j M.omega) :
    M.mem (M.ordered (M.ordered s' t') f') S := by
  obtain ⟨k,_,sm,_,fm,w⟩ := tree.read.mp p
  have jk : M.sub j k := fun _ h => (pair_domain sm (ss _ (sx.2 _ h).2)).1
  exact tree.read.mpr ⟨j,jw,sx,tx,fx,w.initial clk sm fm jk sx fx ss ff⟩
end Current
end Arena
end IU13B1.Neeman
