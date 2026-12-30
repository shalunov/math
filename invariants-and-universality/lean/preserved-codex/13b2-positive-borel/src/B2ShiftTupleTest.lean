import B2MountedRefusal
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

/-- The two tuple truth values agree for assignments related by f. -/
def pullTest (V : ZFCModel.{0}) (X f U D W E : V.obj) :=
  ∀ s, V.mem s X → V.mem s U → ∀ t, V.mem t X → V.mem t W →
    BoundedSeedPull V X s f t → (V.mem s D ↔ V.mem t E)

theorem pullTest.form (V : ZFCModel.{0}) :
    Adm V (fun X s => pullTest V X (s 0) (s 1) (s 2) (s 3) (s 4)) := by
  have gr := graphIn_adm_wide V 18
  have lift := ((gr 6 7 8 (by decide) (by decide) (by decide)).iff
    (((gr 5 7 9 (by decide) (by decide) (by decide)).and
      (gr 0 9 8 (by decide) (by decide) (by decide))).some 9)).all 8 |>.all 7
  have right := ((Emb.member V 6 3).imp (lift.imp
    ((Emb.member V 5 2).iff (Emb.member V 6 4)))).all 6
  refine (((Emb.member V 5 1).imp right).all 5).congr ?_
  intro X s
  simp (disch := decide) only [pullTest,BoundedSeedPull,Function.update_self,Function.update_of_ne]

theorem pullTest.transport (e : Elementary V X Y j) (fx : V.mem f X)
    (ux : V.mem U X) (dx : V.mem D X) (wx : V.mem W X) (ex : V.mem E X)
    (h : pullTest V X f U D W E) :
    pullTest V Y (V.app j f) (V.app j U) (V.app j D) (V.app j W) (V.app j E) := by
  let a := push f (push U (push D (push W (V.env E))))
  have base (i : Nat) (v : i < 5) : V.mem (a i) X := by
    have hv : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact fx
    · exact ux
    · exact dx
    · exact wx
    · exact ex
  exact (elementary_transfer_parameters e (pullTest.form V) 5 a fx base).mp h

theorem pullTest.injection (e : Elementary V X Y j) (tx : V.isTrans X)
    (ty : V.isTrans Y) (ax : V.mem A X) (bx : V.mem B X) (fx : V.mem f X)
    (h : Elementary V A B f) (d : V.Map (V.app j f) (V.app j A) (V.app j B)) :
    V.InjOn (V.app j f) (V.app j A) := by
  have old : injectionCell V X f := by
    intro a ha b hb c hc p q
    have g := (graphIn_iff tx fx ha hc).mp p
    have k := (graphIn_iff tx fx hb hc).mp q
    exact h.2.1 _ _ (pair_domain h.1 g).1 (pair_domain h.1 k).1
      ((map_at h.1 g).trans (map_at h.1 k).symm)
  have step : injectionCell V Y (V.app j f) := (e.transfer3 (injectionCell.form V) fx ax bx).mp old
  intro a b ha hb eq
  have c := ty _ (e.1.2 _ bx).1 _ (d.2 _ hb).1
  have v := ty _ (e.1.2 _ ax).1
  have w := (e.1.2 _ fx).1
  exact step _ (v _ ha) _ (v _ hb) _ c ((graphIn_iff ty w (v _ ha) c).mpr
    (eq ▸ (d.2 _ ha).2)) ((graphIn_iff ty w (v _ hb) c).mpr (d.2 _ hb).2)

end IU13B2.Dyadic.InternalTree.Loom
