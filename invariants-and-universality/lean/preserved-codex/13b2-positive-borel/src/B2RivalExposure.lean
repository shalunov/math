import B2RowParameters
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
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {C EL ER ML MR Fl Fr Bdy o : V.obj}

theorem rankFragment.values
    (p : playBase G δ (V.ordered X f) τ W A) (l : Inaccessible V δ)
    (s : levels V δ H) (o : V.Ordinal η) (v : V.mem α η) (q : V.mem τ α)
    (r : rankFragment V V.omega V.empty δ H G.C (V.app W τ) A X f κ N α η) :
    ∃ U D T, playRow V G.C A (V.app W τ) α η U D T ∧
      replyReads G H δ (V.ordered X f) κ α U D N ∧
      (∀ c z, V.atPair N c z → V.mem c G.C ∧ V.Map z V.omega (V.app H κ)) := by
  obtain ⟨k,T,t,g⟩ := r
  obtain ⟨U,D,y⟩ := t.frame o v p.stages q
  obtain ⟨_,_,z⟩ := p.expose l s y
  have e := (widthFragment.read s k).mp g
  exact ⟨U,D,T,y,z _ _ k e,fun _ _ u => ⟨((e _ _).mp u).1,((e _ _).mp u).2.1⟩⟩

theorem replyReads.changeTruth (fr : sharpEMTicketFrame V V.empty U G.C E D)
    (r : replyReads G H δ X ν β U D N)
    {S' : V.obj} (m : SharpEMReads G U V.empty T A B S' Q L) :
    replyReads G H δ X ν β U S' N := by
  intro c z cc map
  obtain ⟨a,b,y,f,x,v,w,p,q,u,k,h,t⟩ := r _ _ cc map
  exact ⟨a,b,y,f,x,v,w,p,q,u,k,h,t.trans ((sharp_actual_em_frame_reader fr m).2 _ _ cc k)⟩

theorem rowLimit.localGraph (v : rowLimit V γ H) (u : V.mem η γ) (l : levels V η L) :
    ∃ Y, V.mem Y (V.app H γ) ∧ V.mem L (V.app H γ) ∧ V.Map L (V.succ η) Y := by
  have b := v.next _ u
  obtain ⟨_,m⟩ := l.1
  have lm : V.Map L (V.succ η) (V.app H (V.succ η)) := by
    refine ⟨m.1,fun i q => ⟨?_,(m.2 _ q).2⟩⟩
    rw [← v.levelsOk.agree l v.ord (below_top u) q]
    exact (v.levelsOk.2 _ (below_top b) _).mpr ⟨i,q,fun _ y => y⟩
  have k := column_level v.levelsOk b
  obtain ⟨D,d⟩ := V.cartesian (V.succ η) (V.app H (V.succ η))
  have e := v.product (v.levelsOk.ordinals v.ord (at_top _ _) _ b) k d
  exact ⟨_,k,rank_subset_mem v.levelsOk e ((V.laws.power_spec _ _).mp (column_map d lm)),lm⟩


end IU13B2.Dyadic.InternalTree.Loom
