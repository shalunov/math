import B2PolicyMovesFuture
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


theorem rowQuotient.constantsAt
    (u : rowQuotient V η H A B X T f I K Z P E F W q ℓ)
    (m : V.Map i X T) (a : subtreeDiagonal V X K I q i) :
    fiberConstants V X T K q i := by
  obtain ⟨j,c⟩ := u.constants
  have e := (u.diagonalGraph m a).unique (u.diagonalGraph c.1 (u.quotient c).diagonal)
  exact e.symm ▸ c

theorem rowQuotient.cofinalAt
    (u : rowQuotient V η H A B X T f I K Z P E F W q ℓ)
    (m : V.Map i X T) (a : subtreeDiagonal V X K I q i)
    (o : V.Cofinality δ δ) (z : V.mem δ X) (s : IU13B1.Large.Small V δ K)
    (y : V.mem w (V.app i δ)) : ∃ β, V.mem β δ ∧ V.mem w (V.app i β) := by
  have c := u.constantsAt m a
  obtain ⟨j,D,g,b,n,rfl⟩ := u.pull (u.target _ (m.2 _ z).1 _ y)
  obtain ⟨h,r,e⟩ := IU1796.History.constant_graph D z
  rw [← u.constantCompare c b r z e] at y
  obtain ⟨R,t,d,l⟩ := (u.memHit b n r).mp y
  obtain ⟨g',m',v⟩ := chartRestrict n t (fun _ z => z)
  have low : V.Map g' R δ := by
    refine ⟨m'.1,fun x w => ⟨?_,(m'.2 _ w).2⟩⟩
    rw [v _ w,← e _ (t _ w)]
    exact (l _ (t _ w)).mp w
  have b' : fiberIndex V I K f j R := ⟨b.label,fun _ w => b.sub _ (t _ w),d⟩
  obtain ⟨α,p',k⟩ := s
  obtain ⟨β,p,b₁⟩ := regularSmallImage o p' (ZFCModel.trans (sub_bound b'.sub) k) low
  have x := u.stock.tr _ z _ p
  obtain ⟨h',n',e'⟩ := IU1796.History.constant_graph R x
  refine ⟨β,p,?_⟩
  rw [← u.restrict b n m' t d v,← u.constantCompare c b' n' x e']
  exact (u.memHit b' m' n').mpr ⟨R,fun _ m => m,d,fun _ m =>
    iff_of_true m (by dsimp only; rw [e' _ m]; exact b₁ _ m)⟩

end IU13B2.Dyadic.InternalTree.Loom
