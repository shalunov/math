import B2FoldTruthSound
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


theorem foldTuples.rank (h : Inaccessible V η) (v : levels V η L)
    (a : V.mem A (V.app L η)) (m : V.mem n (V.app L η)) :
    ∃ U, V.mem U (V.app L η) ∧ codes V n A U := by
  have tx := v.trans h.1.1 (at_top _ _)
  obtain ⟨U,u,t⟩ := innerTables.rank h v _ m _ a
  exact ⟨U,u,fun _ => ⟨fun z => (t _ (tx _ u _ z)).mp z,
    fun f => (t _ (rank_map_mem h v m a f)).mpr f⟩⟩

theorem foldTruth.rank (h : Inaccessible V η) (v : levels V η L)
    (a : V.mem A (V.app L η)) (b : V.mem B (V.app L η)) (e : Elementary V A B j) :
    foldTruth V (V.app L η) V.omega A B j := by
  have tx := v.trans h.1.1 (at_top _ _)
  refine ⟨e.1,(foldInj.iff e.1).mpr e.2.1,?_⟩
  intro n p
  have m := tx _ (rank_omega_mem h v) _ p
  obtain ⟨U,u,s⟩ := foldTuples.rank h v a m
  obtain ⟨W,w,t⟩ := foldTuples.rank h v b m
  obtain ⟨H,y,r⟩ := foldLeast.build h v u w s t
  refine ⟨U,u,W,w,H,y,fun _ _ => s _,fun _ _ => t _,
    r.closed s t (innerRules.rank v) tx m (fun _ q _ l => rank_subset_mem v q l) u w,?_⟩
  intro D E z f g q l d
  apply e.2.2 _ p _ _ s t _ _ ((r _ _).mp z).2.2 _ _ g l
  intro i a₁
  obtain ⟨x,x₁,y,y₁,k⟩ := d _ a₁
  rw [map_at ((s _).mp g) x₁,map_at e.1 y₁,map_at ((t _).mp l) k]

theorem foldTruth.transfer (h : Inaccessible V η) (v : levels V η L)
    (e : Elementary V (V.app L η) X i) (t : V.isTrans X) (o : V.app i V.omega = V.omega)
    (a : V.mem A (V.app L η)) (b : V.mem B (V.app L η))
    (m : Elementary V A B j) :
    Elementary V (V.app i A) (V.app i B) (V.app i j) := by
  have f := innerEmbedding.ofFull e (v.trans h.1.1 (at_top _ _)) t
  have g : foldTruth V X (V.app i V.omega) (V.app i A) (V.app i B) (V.app i j) :=
    (f.read (foldTruth.ticket V 0 1 2 3) (push V.omega (push A (push B (V.env j))))
      (by rintro (_|_|_|k); exact rank_omega_mem h v; exact a; exact b;
          exact rank_map_mem h v a b m.1)).mp (foldTruth.rank h v a b m)
  rw [o] at g
  exact g.sound (innerGround.image h v e t).lists (e.1.2 _ a).1 (e.1.2 _ b).1

end IU13B2.Dyadic.InternalTree.Loom
