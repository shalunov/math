import B2PolicyMovesProgram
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


theorem rowQuotient.lowReps
    (u : rowQuotient V η H A B X T f I K Z P E F W q ℓ)
    (m : V.Map i X T) (a : subtreeDiagonal V X K I q i)
    (h : V.mem β X) (y : V.mem w (V.app i β))
    (r : V.Product K β R) (t : V.Product (V.power R) I U) :
    ∃ b, V.mem b U ∧ V.mem b W ∧ V.app q b = w := by
  have c := u.constantsAt m a
  obtain ⟨j,D,g,b,n,rfl⟩ := u.pull (u.target _ (m.2 _ h).1 _ y)
  obtain ⟨z,d,e⟩ := IU1796.History.constant_graph D h
  rw [← u.constantCompare c b d h e] at y
  obtain ⟨J,p,l,v⟩ := (u.memHit b n d).mp y
  obtain ⟨g',m',o⟩ := chartRestrict n p (fun _ z => z)
  have low : V.Map g' J β := by
    refine ⟨m'.1,fun x w => ⟨?_,(m'.2 _ w).2⟩⟩
    rw [o _ w,← e _ (p _ w)]
    exact (v _ (p _ w)).mp w
  have b' : fiberIndex V I K f j J := ⟨b.label,fun _ w => b.sub _ (p _ w),l⟩
  have gr : V.mem g' (V.power R) := by
    apply (V.laws.power_spec _ _).mpr
    intro s a₁
    obtain ⟨x,dx,rfl⟩ := low.1 _ a₁
    exact (product_entry r _ _).mpr ⟨b'.sub _ dx,(low.2 _ dx).1⟩
  exact ⟨_,(product_entry t _ _).mpr ⟨gr,b.label⟩,u.rep b' m',u.restrict b n m' p l o⟩

end IU13B2.Dyadic.InternalTree.Loom
