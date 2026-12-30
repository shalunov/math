import B2OwnSurveyCompare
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


theorem marked_step_subset (d : sharpMarkedDefBase V B U W) (l : V.mem x W) : V.sub x U := by
  rcases d with ⟨_,rfl⟩|⟨_,_,_,_,_,_,_,_,_,_,_,_,q⟩
  · have e := ((V.laws.pair_spec _ _ _).mp l).elim id id
    rw [e]
    exact fun _ u => (V.laws.empty_spec _ u).elim
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,r⟩ := q
  obtain ⟨_,_,s⟩ := (r _).mp l
  exact fun _ u => ((s _).mp u).1

theorem marked_level_rank (o : V.Ordinal κ) (v : levels V κ H)
    (k : V.mem i κ) (l : relativeLast V (sharpMarkedDefBase V B) i U) :
    V.sub U (V.app H i) := by
  obtain ⟨F,⟨_,_,rfl,g,s⟩,y⟩ := l
  obtain ⟨_,h⟩ := v.1
  obtain ⟨D,d⟩ := V.cut (V.succ i) (push F (V.env H))
    (fun t => ∃ X Y, V.atPair (t 1) (t 0) X ∧ V.atPair (t 2) (t 0) Y ∧ ¬V.sub X Y)
    (by sets16410)
  change ∀ a, V.mem a D ↔ V.mem a (V.succ i) ∧ ∃ X Y, V.atPair F a X ∧ V.atPair H a Y ∧ ¬V.sub X Y at d
  by_contra b
  have n := (d _).mpr ⟨at_top _ _,_,_,y,(h.2 _ (below_top k)).2,b⟩
  obtain ⟨a,t,e⟩ := V.laws.foundation D (fun z => V.laws.empty_spec _ (z ▸ n))
  obtain ⟨m,X,Y,f,r,u⟩ := (d _).mp t
  have ak : V.mem a κ := ((V.mem_succ _ _).mp m).elim (o.1 _ k _) (fun eq => eq.symm ▸ k)
  rw [←map_at h r] at u
  have prev {b Z} (ba : V.mem b a) (z : V.atPair F b Z) : V.sub Z (V.app H b) :=
    Classical.byContradiction fun j => e _ ba ((d _).mpr ⟨(pair_domain g z).1,_,_,z,
      (h.2 _ (below_top (o.1 _ ak _ ba))).2,j⟩)
  apply u
  intro x i₀
  by_cases c : ∃ b, V.mem b a ∧ a = V.succ b
  · obtain ⟨b,ba,eq⟩ := c
    have z := (g.2 _ ((ordinal_succ_native (ord_mem o k)).1 _ m _ ba)).2
    exact (v.2 _ (below_top ak) _).mpr ⟨b,ba,fun _ e => prev ba z _
      (marked_step_subset ((s _ _ f).1 _ _ ba eq z) i₀ _ e)⟩
  obtain ⟨b,Z,ba,z,xb⟩ := ((s _ _ f).2 c _).mp i₀
  exact v.mono o (below_top ak) ba _ (prev ba z _ xb)

end IU13B2.Dyadic.InternalTree.Loom
