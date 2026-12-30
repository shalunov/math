import B2OwnRoomStable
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


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {M₁ M₂ J₁ J₂ T₁ T₂ k₁ k₂ x₁ y₁ z₁ z₂ X₁ X₂ o₀ o₁ o₂ : V.obj}

theorem boardCore.image (e : IU13B1.Large.Elementary V X Y j) (s : V.isTrans X) (t : V.isTrans Y)
    (o : V.mem V.omega X) (p : V.mem P X) (g : V.mem G₁ X) (m : boardCore V P G₁ n x y M₁ J) :
    V.app j (boardPoint V V.empty n x y M₁ J) =
      boardPoint V V.empty n x y (V.app j M₁) (V.app j J) ∧
    boardCore V (V.app j P) (V.app j G₁) n x y (V.app j M₁) (V.app j J) := by
  have z := s _ g _ m.valid
  obtain ⟨_,w,u,v,b,c⟩ := boardPoint.parts s z
  have r := (actual_selected_omega_fixed e s t o).2
  have k := V.omega_ord.1 _ m.time
  have a := boardPoint.bitFixed e s t o u (fun _ h => k _ (m.first _ h))
  have d := boardPoint.bitFixed e s t o v (fun _ h => k _ (m.second _ h))
  have eq := boardPoint.image e s t z
  rw [r _ V.laws.infinity.1.1,r _ m.time,a,d] at eq
  have h := (e.mem_iff z g).mpr m.valid
  rw [eq] at h
  have f := innerEmbedding.ofFull e s t
  have l := f.table b w p m.issues
  have q := f.table c w p m.answers
  rw [r _ m.time] at l q
  exact ⟨eq,h,m.time,m.first,m.second,l,q⟩

theorem policyIssue.image (e : IU13B1.Large.Elementary V X Y j) (s : V.isTrans X) (t : V.isTrans Y)
    (o : V.mem V.omega X) (p : planIn V X P T E z G₁ K F A f)
    (h : letterBoard V δ P S₁ S₂ d Q T E) (u : boardCore V P G₁ n x y M₁ J)
    (w : V.mem m P) (v : policyIssue V f n x y M₁ J m) :
    policyIssue V (V.app j f) n x y (V.app j M₁) (V.app j J) (V.app j m) := by
  have c := p.plan.inside _ u.valid
  have l := s _ p.positions _ c
  obtain ⟨_,a,b,g,q,_⟩ := boardPoint.parts s l
  have r := (actual_selected_omega_fixed e s t o).2
  have k := V.omega_ord.1 _ u.time
  have i := innerEmbedding.ofFull e s t
  have l' := s _ p.positions _ (h.pending c w)
  have eq := boardPoint.image e s t l'
  rw [r _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1),
    recordAdd.image i (boardPoint.parts s l').2.2.2.2.1 q a (s _ p.positions _ w),r _ u.time,
    boardPoint.bitFixed e s t o b (fun _ z => k _ (u.first _ z)),
    boardPoint.bitFixed e s t o g (fun _ z => k _ (u.second _ z))] at eq
  have read := i.entry p.domain p.region p.policy p.plan.policy
    ((p.plan.turns _).mpr ⟨u.valid,h.here c⟩)
  unfold policyIssue at *
  rw [(u.image e s t o p.positions p.region).1,v,eq] at read
  exact read

end IU13B2.Dyadic.InternalTree.Loom
