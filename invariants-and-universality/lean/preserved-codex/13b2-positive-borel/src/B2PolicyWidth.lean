import B2RetainedPolicy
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

theorem internalTime (h : V.mem n V.omega) :
    n = V.empty ∨ ∃ p, V.mem p V.omega ∧ n = V.succ p :=
  V.induct (push V.empty (V.env V.omega))
    (fun s => s 0 = s 1 ∨ ∃ p, V.mem p (s 2) ∧ s 0 = V.succ p)
    (by sets16410) (.inl rfl) (fun k e _ => .inr ⟨k,e,rfl⟩) n h

theorem tagPolicy.width
    (z : tagPolicy G a₀ d c X ξ τ W A₀ j K L xx RR PP II JJ)
    (t : responseLedger a₀ d Q RR PP II JJ)
    (w : a₀.ext.mem nn a₀.ext.omega) :
    ∃ κ y, V.mem κ δ ∧ a₀.ext.app a₀.F (a₀.ext.app II nn) = a₀.emb.j (V.ordered κ y) := by
  have start {m} (s : rootOffer G a₀ d c X τ W A₀ j K m) :
      ∃ κ y, V.mem κ δ ∧ m = a₀.emb.j (V.ordered κ y) := by
    obtain ⟨κ,N,p,e,_,f⟩ := s
    exact ⟨κ,_,f.upperWidth.1,e⟩
  rcases internalTime w with rfl|⟨k,v,rfl⟩
  · exact start z.start
  obtain ⟨m,u,a⟩ := (t.run.least _ w).1
  rw [map_at a₀.table.1 u]
  rcases ((z.later _ _ v (pair_domain a₀.table.1 u).2).mp a).2 with s|s
  · exact start s
  obtain ⟨_,_,_,_,_,_,_,κ,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,e,_,f⟩ := s
  exact ⟨κ,_,f.upperWidth.1,e⟩

theorem tagPolicy.replyWidth
    (z : tagPolicy G a₀ d c X ξ τ W A₀ j K L xx RR PP II JJ)
    (t : responseLedger a₀ d Q RR PP II JJ)
    (g : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (w : a₀.ext.mem nn a₀.ext.omega) :
    ∃ r μ Y, a₀.emb.j r = a₀.ext.app JJ nn ∧ r = V.ordered μ Y ∧
      a₀.ext.mem (a₀.emb.j μ) (a₀.ext.app (a₀.emb.j d) (a₀.ext.app a₀.F (a₀.ext.app II nn))) := by
  obtain ⟨m,r,ma,ra,e,h,q⟩ := t.old w
  obtain ⟨κ,y,k,b₁⟩ := z.width t w
  obtain ⟨⟨κ',μ,y',Y,rfl,rfl,u⟩,_⟩ := (g.rule.2 _ _ ma ra).mp q
  obtain ⟨rfl,rfl⟩ := ordered_inj (a₀.emb.inj _ _ (e.trans b₁))
  refine ⟨_,μ,Y,h,rfl,?_⟩
  rw [← e,lift_app a₀.emb d₀.1 ma,d₀.2 _ _ k ma,a₀.emb.mem]
  exact u


end IU13B2.Dyadic.InternalTree.Loom
