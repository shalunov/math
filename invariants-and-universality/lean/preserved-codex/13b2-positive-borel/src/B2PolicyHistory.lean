import B2PolicyWidth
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

theorem responseLedger.history
    (t : responseLedger a₀ d Q RR PP II JJ)
    (v₀ : a₀.ext.mem nn a₀.ext.omega) (w : a₀.ext.mem kk a₀.ext.omega)
    (y : nn = kk ∨ a₀.ext.mem nn kk)
    (h : tagWindow a₀.ext (a₀.emb.j ξ) yy ww (a₀.ext.app a₀.F (a₀.ext.app II nn)))
    (q : a₀.ext.Map ww ii (a₀.emb.j ξ)) (b' : takeBits a₀.ext yy (a₀.ext.succ ii) uu) :
    a₀.ext.mem nn (a₀.ext.succ kk) ∧ a₀.ext.mem ii (a₀.ext.succ kk) ∧
    ∃ η₀ i b T, moveTag a₀.ext (a₀.ext.app a₀.F (a₀.ext.app II nn)) η₀ i ii b T ∧
      takeBits a₀.ext uu ii b := by
  obtain ⟨κ,p,n,v,N,e,a,c⟩ := h
  have en := commonDomain a q
  subst n
  have s := t.timed _ _ _ _ _ _ v₀ e
  have r : a₀.ext.mem ii (a₀.ext.succ kk) := by
    rcases y with rfl|g
    · exact s
    exact (a₀.ext.mem_succ _ _).mpr (.inl (((a₀.ext.mem_succ _ _).mp s).elim
      (fun l => (ord_mem a₀.ext.omega_ord w).1 _ g _ l) (fun l => l.symm ▸ g)))
  exact ⟨(a₀.ext.mem_succ _ _).mpr y.symm,r,κ,p,v,N,e,
    (b'.lower (fun _ x => (a₀.ext.mem_succ _ _).mpr (.inl x))).mpr c⟩

theorem responseLedger.pass
    (t : responseLedger a₀ d Q RR PP II JJ) (o : V.Ordinal κ)
    (w : a₀.ext.mem kk a₀.ext.omega) (y : nn = kk ∨ a₀.ext.mem nn kk)
    (a : a₀.ext.mem (a₀.emb.j μ) (a₀.ext.app (a₀.emb.j d) (a₀.ext.app a₀.F (a₀.ext.app II nn))))
    (g : a₀.ext.mem (a₀.ext.app (a₀.emb.j d) (a₀.ext.app a₀.F (a₀.ext.app II kk))) (a₀.emb.j κ)) :
    V.mem μ κ := by
  have h := Rise.trans_image a₀.emb o.1
  apply (a₀.emb.mem _ _).mp
  rcases y with rfl|u
  · exact h _ g _ a
  exact h _ (h _ g _ (t.run.larger _ _ w u)) _ a


end IU13B2.Dyadic.InternalTree.Loom
