import IU13BMountCurrentUnions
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
variable {X V O J μ I E G c h₀ T₀ p₀ s' t' u' k' m' g' : M.obj}
open IU13B2.Dyadic.InternalTree

theorem Chain.through {A : M.obj → M.obj → Prop} (x : Chain M X p Γ Z)
    (game : Contest M Clock Γ Z A) (pm : M.Map p M.omega M.two) :
    ∃ t f, Through M Γ Z p t f := by
  obtain ⟨b,f,bm,fm,past⟩ := x.unions
  refine ⟨b,f,pm,bm,fm,?_⟩
  intro n nw
  obtain ⟨s,t,u,h,k,kw,nk,sm,tm,um⟩ := x.wide _ nw
  obtain ⟨node,sp,_⟩ := x.view _ _ _ h
  obtain ⟨tb,uf⟩ := past _ _ _ h
  obtain ⟨q,qm,qp⟩ := actual_typed_raw_prefix pm nw
  obtain ⟨a,am,ab⟩ := actual_typed_raw_prefix bm nw
  obtain ⟨c,cm,cf⟩ := actual_typed_raw_prefix fm nw
  have sub := M.omega_ord.2.1 _ kw _ nk
  exact ⟨_,_,_,qm,qp,am,ab,cm,cf,game.2.2.2 _ _ _ _ _ _ _ node nw qm
    (nested_typed_raw_prefix pm qm sm qp sp sub) am (nested_typed_raw_prefix bm am tm ab tb sub) cm
    (nested_typed_raw_prefix fm cm um cf uf sub)⟩

theorem Chain.won {A : M.obj → M.obj → Prop} (x : Chain M X p Γ Z)
    (game : Contest M Clock Γ Z A) (read : Read M Clock p l r)
    (rl : real M l) (rr : real M r) : A l r := by
  obtain ⟨t,f,q⟩ := x.through game read.1
  exact (game.1 _ _ rl rr).mpr ⟨_,_,_,read,q⟩

end Current
end Arena
end IU13B1.Neeman
