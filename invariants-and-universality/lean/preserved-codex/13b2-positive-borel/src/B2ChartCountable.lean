import B2ChartImage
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


theorem chartCountableImage (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (wx : V.mem V.omega X) (tx : V.mem T X) (rx : V.mem ρ X)
    (r : V.Map ρ V.omega T) (u : V.Onto ρ V.omega T)
    (y : V.obj) (m : V.mem y (V.app j T)) : ∃ t, V.mem t T ∧ V.app j t = y := by
  have adm : Adm V (fun Z s => ∀ t, V.mem t Z → V.mem t (s 0) →
      ∃ i, V.mem i Z ∧ V.mem i (s 1) ∧ graphIn V Z (s 2) i t) := by
    refine (((Emb.member V 3 0).imp (((Emb.member V 4 1).and
      (graphIn_adm V 2 4 3 (by decide) (by decide) (by decide))).some 4)).all 3).congr ?_
    intro Z s
    simp (disch := decide) only [Function.update_self,Function.update_of_ne]
  have v := (e.transfer3 adm tx wx rx).mp (by
    intro t x h
    obtain ⟨i,z,rfl⟩ := u t h
    exact ⟨i,a _ wx _ z,z,(graphIn_iff a rx (a _ wx _ z) x).mpr (r.2 _ z).2⟩)
  have w := b _ (e.1.2 _ tx).1 _ m
  obtain ⟨i,iy,iw,z⟩ := v _ w m
  have h := actual_selected_omega_fixed e a b wx
  change V.mem i (V.app j V.omega) at iw
  rw [h.1] at iw
  have q := (graphIn_iff b (e.1.2 _ rx).1 iy w).mp z
  have m₁ := e.atPair a b rx (r.2 _ iw).2
  rw [h.2 _ iw] at m₁
  have d := elementary_literal_map_image e a b wx tx rx r
  exact ⟨_,(r.2 _ iw).1,(map_at d m₁).symm.trans (map_at d q)⟩

theorem chartCountableFixed (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (wx : V.mem V.omega X) (tx : V.mem T X) (rx : V.mem ρ X)
    (r : V.Map ρ V.omega T) (u : V.Onto ρ V.omega T) (tr : V.isTrans T) :
    V.app j T = T ∧ ∀ x, V.mem x T → V.app j x = x := by
  have point x (m : V.mem x T) (ih : ∀ y, V.mem y x → V.app j y = y) : V.app j x = x := by
    apply V.laws.ext
    intro y
    constructor
    · intro v
      obtain ⟨t,z,rfl⟩ := chartCountableImage e a b wx tx rx r u y
        (e.map_trans b tx tr _ ((e.mem_iff (a _ tx _ m) tx).mpr m) _ v)
      have w := (e.mem_iff (a _ tx _ z) (a _ tx _ m)).mp v
      exact (ih t w).symm ▸ w
    intro v
    have d := (e.mem_iff (a _ tx _ (tr _ m _ v)) (a _ tx _ m)).mpr v
    rwa [ih _ v] at d
  have fix x (m : V.mem x T) : V.app j x = x := by
    obtain ⟨D,d⟩ := V.cut T (V.env j) (fun s => ¬ V.atPair (s 1) (s 0) (s 0)) (by sets16410)
    change ∀ y, V.mem y D ↔ V.mem y T ∧ ¬ V.atPair j y y at d
    by_contra g
    have v := (d _).mpr ⟨m,fun z => g (map_at e.1 z)⟩
    obtain ⟨t,p,q⟩ := V.laws.foundation D (fun u => V.laws.empty_spec _ (u ▸ v))
    obtain ⟨t₁,t₂⟩ := (d _).mp p
    have l := point _ t₁ (fun y w => map_at e.1 (by
      by_contra z
      exact q _ w ((d _).mpr ⟨tr _ t₁ _ w,z⟩)))
    have p₁ := (e.1.2 _ (a _ tx _ t₁)).2
    rw [l] at p₁
    exact t₂ p₁
  refine ⟨V.laws.ext _ _ (fun y => ?_),fix⟩
  constructor
  · intro v
    obtain ⟨t,z,rfl⟩ := chartCountableImage e a b wx tx rx r u y v
    rwa [fix _ z]
  intro v
  have d := (e.mem_iff (a _ tx _ v) tx).mpr v
  rwa [fix _ v] at d


end IU13B2.Dyadic.InternalTree.Loom
