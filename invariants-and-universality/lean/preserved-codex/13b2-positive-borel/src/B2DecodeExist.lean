import B2DecodeTicket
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

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}



theorem stageDecoding.exists (V : ZFCModel.{0}) (a E : V.obj) :
    ∃ A B f, stageDecoding V a E A B f := by
  obtain ⟨_,_,_,h,b,ω⟩ := Fragment.universe_above V (V.pair a E)
  have l := h.transitive _ b
  have b₀ := l _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have b₁ := l _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨A,R,f,_,_,d⟩ := assembly (stage h ω) b₀ b₁
  have s' : V.sub A a := fun _ z => ((d.domain _).mp z).1
  obtain ⟨B,q⟩ := V.cut R (push A (V.env f))
    (fun s => ∃ x, V.mem x (s 1) ∧ V.atPair (s 2) x (s 0)) (by sets16410)
  change ∀ y, V.mem y B ↔ V.mem y R ∧ ∃ x, V.mem x A ∧ V.atPair f x y at q
  have m : V.Map f A B := ⟨d.graph.1,fun _ z => ⟨(q _).mpr
    ⟨(d.graph.2 _ z).1,_,z,(d.graph.2 _ z).2⟩,(d.graph.2 _ z).2⟩⟩
  refine ⟨A,B,f,s',m,?_,fun _ z => ((q _).mp z).2,?_,?_⟩
  · intro y t z u
    obtain ⟨_,x,v,e⟩ := (q _).mp t
    obtain ⟨i,_,_,r⟩ := ((d.segment _ _ (s' _ v) e).2 _).mp u
    exact (pair_domain m r).2
  · intro x t f'
    by_contra no
    exact d.insert (stage h ω) b₀ b₁ t no f'
  intro x t y _ p z _
  rw [(d.segment _ _ (s' _ t) p).2]
  exact ⟨fun ⟨i,_,e,r⟩ => ⟨i,(pair_domain m r).1,e,r⟩,
    fun ⟨i,v,e,r⟩ => ⟨i,s' _ v,e,r⟩⟩

theorem stageDecoding.size (s' : stageDecoding V a E A B f) : V.AtMost B a :=
  ZFCModel.trans (fixedBoundOnto s'.2.1 (fun _ t => by
    obtain ⟨i,z,p⟩ := s'.2.2.2.1 _ t
    exact ⟨_,z,map_at s'.2.1 p⟩)) (sub_bound s'.1)

theorem stageDecoder.regular (v : levels V θ H) (h : V.Cofinality θ θ)
    (w : V.mem V.omega θ) : stageDecoder V (V.app H θ) := by
  intro a z o E _
  obtain ⟨A,B,f,p⟩ := stageDecoding.exists V a E
  have k := levelsHeight v h.1.1 o z
  have x := rank_subset_mem v z p.1
  have y := wideTrans k h v p.size p.2.2.1
  exact ⟨_,x,_,y,_,regularMapInside v h w k p.2.1 (sub_bound p.1) x y,p⟩

end IU13B2.Dyadic.InternalTree.Loom
