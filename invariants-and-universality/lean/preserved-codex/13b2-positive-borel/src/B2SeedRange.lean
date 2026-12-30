import B2ShiftedOpening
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

theorem seed_value_preimage (e : Elementary V X Y j)
    (tx : V.isTrans X) (ty : V.isTrans Y) (a : V.mem f X)
    (hx : V.mem x Y) (hy : V.mem y Y) (p : V.atPair (V.app j f) x y)
    (u : ∀ i z, V.atPair (V.app j f) i z → z = y) :
    ∃ b, V.mem b X ∧ V.app j b = y := by
  have adm : Adm V (fun Z s => ∃ v, V.mem v Z ∧ ∃ w, V.mem w Z ∧ graphIn V Z (s 0) v w) := by
    refine (((graphIn_adm V 0 3 4 (by decide) (by decide) (by decide)).some 4).some 3).congr ?_
    intro Z s
    simp (disch := decide) only [Function.update_self,Function.update_of_ne]
  obtain ⟨i,v,z,w,r⟩ := (e.transfer3 adm a a a).mpr
    ⟨x,hx,y,hy,(graphIn_iff ty (e.1.2 _ a).1 hx hy).mpr p⟩
  exact ⟨z,w,u _ _ (elementary_atPair_image e tx ty a v w ((graphIn_iff tx a v w).mp r))⟩

theorem seed_range (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (coords : SelectedCoordinates V ℓ κ I J N D P Z)
    (cover : ∀ s, V.mem s I → ∃ f, V.mem f X ∧ V.app j f = s) :
    ∀ y, V.mem y ℓ → ∃ b, V.mem b X ∧ V.app j b = y := by
  intro y h
  obtain ⟨s,ss⟩ := intrinsic_seed_constant_map (D := V.succ V.empty) h
  have unique : ∀ i, V.mem i (V.succ V.empty) → i = V.empty :=
    fun i b => ((V.mem_succ _ _).mp b).resolve_left (V.laws.empty_spec i)
  have w := (coords.members _).mpr
    ⟨⟨_,V.laws.infinity.1.2 _ V.laws.infinity.1.1,ss.1⟩,
      fun _ _ _ p q => (unique _ (pair_domain ss.1.map p).1).trans (unique _ (pair_domain ss.1.map q).1).symm⟩
  obtain ⟨f,a,rfl⟩ := cover _ w
  have p := ss.2 _ (at_top _ _)
  have my := (e.1.2 _ a).1
  have z : V.mem V.empty Y := ty _ (ty _ (ty _ my _ p) _
    ((V.laws.pair_spec _ _ _).mpr (.inl rfl))) _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  refine seed_value_preimage e tx ty a z (Emb.edge_mem ty my p) p ?_
  intro i v q
  exact (map_at ss.1.map q).symm.trans (map_at ss.1.map (ss.2 _ (pair_domain ss.1.map q).1))

end IU13B2.Dyadic.InternalTree.Loom
