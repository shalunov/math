import B2PolicyHistory
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}

theorem tagPolicy.persist
    (z : tagPolicy G a₀ d c X ξ τ W A₀ j K L xx RR PP II JJ)
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (t : responseLedger a₀ d Q RR PP II JJ)
    (l : Woodin V δ) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (a : V.mem p V.omega) (o : V.mem n V.omega) (m₀ : V.Map f n ξ)
    (h₀ : tagWindow a₀.ext (a₀.emb.j ξ) yy (a₀.emb.j f)
      (a₀.ext.app a₀.F (a₀.ext.app II (a₀.emb.j p))))
    (r₀ : a₀.emb.j r = a₀.ext.app JJ (a₀.emb.j p))
    (m₁ : V.Map w (V.succ n) ξ) (e : V.sub f w)
    (x₀ : takeBits a₀.ext xx (a₀.emb.j (V.succ n)) (a₀.emb.j u))
    (y₀ : takeBits a₀.ext yy (a₀.emb.j (V.succ n)) (a₀.emb.j v))
    (g : V.atPair L (V.ordered f r) β)
    (rec₀ : freshRecord G a₀ d c X τ W A₀ w (V.succ n) u v β κ N)
    (hit : recordHit a₀ d (V.ordered p (V.ordered (V.succ n) v)) κ N ee)
    (k₁ : V.atPair K (V.ordered w (V.ordered κ (V.ordered (V.ordered p (V.ordered (V.succ n) v)) N))) β)
    (k₂ : a₀.ext.mem kk a₀.ext.omega)
    (k₃ : a₀.emb.j p = kk ∨ a₀.ext.mem (a₀.emb.j p) kk)
    (k₄ : a₀.ext.mem (a₀.ext.app (a₀.emb.j d) (a₀.ext.app a₀.F (a₀.ext.app II kk)))
      (a₀.ext.app (a₀.emb.j d) (a₀.ext.app a₀.F ee))) :
    a₀.ext.atPair RR (a₀.ext.app PP (a₀.ext.succ kk)) (a₀.ext.app a₀.F ee) := by
  apply (z.later _ _ k₂ (a₀.table.1.2 _ hit.1).1).mpr
  refine ⟨k₄,.inr ?_⟩
  have pw := (rank_nat a₀.emb).mpr a
  obtain ⟨r',μ,Y,j',e',g'⟩ := z.replyWidth t h d₀ pw
  have E := a₀.emb.inj _ _ (r₀.trans j'.symm)
  rw [← E] at e'
  rw [a₀.emb.succ] at y₀
  obtain ⟨u',v',p'⟩ := t.history pw k₂ k₃ h₀ (lift_map a₀.emb m₀) y₀
  rw [hit.2.2.1] at k₄
  have wf := t.pass (ord_mem l.1.1.1 rec₀.upperWidth.1) k₂ k₃ g' k₄
  exact ⟨p,n,u,v,f,w,r,κ,μ,N,Y,β,a,u',o,v',m₀,m₁,e,x₀,p',r₀,e',wf,g,hit.2.1,k₁,rec₀⟩


end IU13B2.Dyadic.InternalTree.Loom
