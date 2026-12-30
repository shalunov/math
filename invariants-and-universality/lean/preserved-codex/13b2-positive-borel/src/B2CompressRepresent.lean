import B2CompressRead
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



theorem subtreeRoster.lower (r : subtreeRoster V A I K E W)
    (r' : subtreeRoster V (V.app H η) I K E L) (h : Inaccessible V η) (v : levels V η H)
    (k₀ : V.mem K (V.app H η)) (d : smallDiagram V B (V.app H η) p)
    (a : V.mem x W) (c : transportBound V B x) :
    ∃ y, V.mem y L ∧ transportCode V p x y := by
  obtain ⟨f,s',D,C,rfl,_,u,e,z,l,m⟩ := r.entry a
  have m' : V.Map f D B := ⟨m.1,fun _ w =>
    ⟨c _ _ rfl _ _ (m.2 _ w).2,(m.2 _ w).2⟩⟩
  obtain ⟨g,t,q⟩ := d.transport m'
  have low := returnClosed.rank h v k₀ (V.pair D g) D
    ((V.laws.pair_spec _ _ _).mpr (.inl rfl)) l _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)) t
  exact ⟨_,(r'.2 _ low _ u).mpr ⟨_,_,e,z,l,t⟩,_,_,_,rfl,rfl,q⟩

theorem subtreeRoster.simultaneous (r : subtreeRoster V A I K E W)
    (r' : subtreeRoster V (V.app H η) I K E L) (h : Inaccessible V η) (v : levels V η H)
    (k₀ : V.mem K (V.app H η)) (u : V.Map b D W) (l : V.mem D (V.app H η)) :
    ∃ g, V.Map g D L ∧ ∀ i j, V.mem i D → V.mem j D → ∀ F flag,
      (ShortExtenderRead V F (V.app b i) (V.app b j) flag ↔
       ShortExtenderRead V F (V.app g i) (V.app g j) flag) := by
  obtain ⟨B,p,d,z⟩ := r.compress u h v l k₀
  have c {i} (a : V.mem i D) : transportBound V B (V.app b i) := fun _ _ e _ _ t =>
    (z _).mpr ⟨_,_,_,_,_,(u.2 _ a).2,e,t⟩
  obtain ⟨R,m⟩ := V.relate D L (push b (V.env p)) (fun s =>
    ∃ x, V.atPair (s 2) (s 0) x ∧ transportCode V (s 3) x (s 1))
      (by unfold transportCode transportGraph; int16410)
  change V.Rel D L R (fun i y => ∃ x, V.atPair b i x ∧ transportCode V p x y) at m
  obtain ⟨g,t,w⟩ := select m (fun _ a => by
    obtain ⟨y,q,s'⟩ := r.lower r' h v k₀ d (u.2 _ a).1 (c a)
    exact ⟨_,q,_,(u.2 _ a).2,s'⟩)
  have e {i} (a : V.mem i D) : transportCode V p (V.app b i) (V.app g i) := by
    obtain ⟨x,m',q⟩ := w _ a
    rw [map_at u m']
    exact q
  exact ⟨_,t,fun _ _ a a' => d.read (e a) (e a') (c a) (c a')⟩


end IU13B2.Dyadic.InternalTree.Loom
