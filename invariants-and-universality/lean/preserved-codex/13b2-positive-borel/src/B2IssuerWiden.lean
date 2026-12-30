import B2RetainedWidth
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

/-- A long issuer on an initial small carrier also issues a genuine
    short arrow on a rank segment containing any prescribed old small set.
    The long graph, its mark and both ordinals stay unchanged. -/
theorem wider_issuer (a : NominalIssuer V δ W Z κ ℓ θ F R Y j)
    (old : V.mem U (V.app W δ)) :
    ∃ η, V.mem η δ ∧ V.mem U (V.app W η) ∧ V.mem F (V.app W η) ∧ V.mem κ (V.app W η) ∧
      Nonempty (localMove V δ W Z κ ℓ θ R Y j (V.app W η)) := by
  have r := a.v.ordinals a.h.1.1 (at_top _ _) _ a.kδ
  have q := rank_pair_mem a.h a.v old (rank_pair_mem a.h a.v a.ax r)
  obtain ⟨η,lt,s⟩ := (a.v.2 _ (at_top _ _) _).mp q
  have tr := a.v.trans a.h.1.1 (below_top lt)
  have w := tr _ (s _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)))
  have k := w κ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  have b : NominalIssuer V δ W Z κ ℓ θ (V.app W η) R Y j :=
    ⟨a.h,a.v,a.kδ,a.ωκ,a.kell,a.ellδ,a.θo,a.δθ,a.r,a.ty,a.el,a.fixed,a.jump,
      a.inside,a.agree,column_level a.v lt,_,k⟩
  exact ⟨η,lt,s _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),
    w _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),k,choose_local_move b tr⟩

theorem acceptedShift.widen (q : acceptedShift a₀ Q m κ μ N Z θ)
    (old : V.mem U (V.app a₀.H δ)) :
    ∃ F η ℓ R Y j π π', ∃ e : localMove V δ a₀.H Z κ ℓ θ R Y j F,
    ∃ b : localMove V δ a₀.H Z κ ℓ θ R Y j (V.app a₀.H η),
      V.mem η δ ∧ V.mem U (V.app a₀.H η) ∧ V.mem F (V.app a₀.H η) ∧
      V.mem κ (V.app a₀.H η) ∧ V.mem μ (V.app b.f κ) ∧
      V.atPair (V.app j Q) (V.app j m) (V.ordered μ N) ∧
      V.sub π π' ∧ V.atPair π' F (V.app j F) ∧
      NominalOldStep a₀.emb F e.T e.f (a₀.emb.j (V.app j F)) (a₀.emb.j π) ∧
      NominalOldStep a₀.emb (V.app a₀.H η) b.T b.f (a₀.emb.j (V.app j (V.app a₀.H η))) (a₀.emb.j π') := by
  obtain ⟨_,F,ℓ,R,Y,j,e,l,_,_,_,p,π,el,sub,rt⟩ := q
  obtain ⟨η,d,u,f,k,⟨b⟩⟩ := wider_issuer e.issuer old
  obtain ⟨π',el',sub',step⟩ := b.root
  have agree (x) (v : V.mem x (V.app a₀.H η)) : V.atPair π' x (V.app j x) := by
    have z := (el'.1.2 _ v).2
    rw [map_at b.issuer.el.1 (sub' _ z)]
    exact z
  refine ⟨F,η,ℓ,R,Y,j,π,π',e,b,d,u,f,k,(b.jumps k).2.1 _ l,p,?_,agree _ f,rt,(step _).1⟩
  intro z h
  obtain ⟨x,v,rfl⟩ := el.1.1 _ h
  have w := agree _ (b.before _ f _ v)
  rwa [map_at b.issuer.el.1 (sub _ h)] at w


end IU13B2.Dyadic.InternalTree.Loom
