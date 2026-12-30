import IU13BMountSlotUnpack
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


structure Crossing (e : Equipped a₀ Tree Subtype High Cap) (w u p q η ξ args σ f h : M.obj) : Prop where
  oldLevel : M.mem η (M.succ θ)
  nextLevel : M.mem ξ (M.succ θ)
  gap : M.mem (M.succ ξ) η
  fm : M.Map f M.omega (M.app Tower η)
  hm : M.Map h M.omega (M.app Tower ξ)
  am : M.Map args q (M.app Tower ξ)
  size : M.sub p q
  pr : Perm M q σ
  front : ∀ i, M.mem i p → M.app args i = M.app f i
  order : ∀ i, M.mem i q → M.app h i = M.app args (M.app σ i)
  oldTruth : Loom.typeTruth M (M.app e.lang w) (M.app a₀.sats η) f (M.app e.payload w)
  nextTruth : Loom.typeTruth M (M.app e.lang u) (M.app a₀.sats ξ) h (M.app e.payload u)

theorem crossing (wt : M.mem w e.atoms.types) (wa : M.atPair e.atoms.arity w p)
    (ut : M.mem u e.atoms.types) (ua : M.atPair e.atoms.arity u q)
    (ex : M.atPair e.atoms.exceeds u w) :
    ∃ η ξ args σ f h, Crossing e w u p q η ξ args σ f h := by
  obtain ⟨q',p',_,_,ξ,η,_,args,Y,Z,σ,aq,ap,sub,_,_,_,_,_,⟨_,rfl,gap⟩,rk,
    am,ym,zm,pm,inj,sur,pre,post,⟨_,rfl,old⟩,⟨_,rfl,new⟩⟩ := (e.ext.2 _ _ ut wt).mp ex
  obtain rfl := (map_at e.ar wa).symm.trans (map_at e.ar ap)
  obtain rfl := (map_at e.ar ua).symm.trans (map_at e.ar aq)
  obtain ⟨he,f,fm,fr,ft⟩ := unpack_row wt ap old
  obtain ⟨hx,h,hm,hr,ht⟩ := unpack_row ut aq new
  obtain ⟨_,rank⟩ := a₀.lev.1
  refine ⟨η,ξ,args,σ,f,h,he,hx,gap,fm,hm,?_,sub,⟨pm,?_,?_⟩,?_,?_,ft,ht⟩
  · rw [map_at rank rk]; exact am
  · intro i j ia ja eq
    exact inj _ _ _ ia ja (pm.2 _ ia).2 (eq.symm ▸ (pm.2 _ ja).2)
  · intro z za
    obtain ⟨i,ia,iz⟩ := sur _ za
    exact ⟨i,ia,map_at pm iz⟩
  · intro i hi
    obtain ⟨_,yi,ai⟩ := pre _ hi
    rw [←fr _ hi,map_at ym yi,map_at am ai]
  intro i hi
  obtain ⟨_,_,pi,zi,ai⟩ := post _ hi
  rw [←hr _ hi,map_at zm zi,map_at pm pi,map_at am ai]

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
