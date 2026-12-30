import B2RowNamed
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

variable {G : SharpEMDecoder V} {b' : V.obj}

theorem originalPair.realize (p : originalPair G δ X γ H A j i)
    (a : Inaccessible V δ) (v : levels V δ W) (k : V.mem κ δ)
    (l : playRow V G.C A (V.app H γ) j b U D T)
    (r : playRow V G.C A (V.app H γ) i b' U' D' T)
    (n : namedClipping G W δ X (V.app H γ) T κ N) :
    namedReads G W δ X κ j i U D U' D' N := by
  intro c z g m
  obtain ⟨f,h,y,o,mf,mh,my,pf,ph,py,yA⟩ := p.inputs a v k m
  have rep : V.atPair N c z ↔ V.atPair T c y :=
    (n c z).trans ((Iff.intro (fun s => s.2.2) (fun q => ⟨g,m,q⟩)).trans
      (typeTrial.read o mf mh my pf ph py))
  obtain ⟨u,s,us,q⟩ := l.expose g yA my
  obtain ⟨w,t,wt,q'⟩ := r.expose g yA my
  have lift {B x : V.obj} (le : V.sub (V.app H γ) B)
      (u : V.Map x V.omega (V.app H γ)) : V.Map x V.omega B :=
    ⟨u.1,fun _ b => ⟨le _ (u.2 _ b).1,(u.2 _ b).2⟩⟩
  exact ⟨f,h,y,u,w,lift l.contains mf,lift l.contains mh,lift l.contains my,
    lift r.contains mf,lift r.contains mh,lift r.contains my,pf,ph,py,s,t,us,wt,
    rep.trans q,rep.trans q'⟩


end IU13B2.Dyadic.InternalTree.Loom
