import B2OwnBoundDesk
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


variable {J₁ U₁ E₁ C₁ R₁ F₁ A₁ L₀ L₁ D₀ D₁ E₀ W₀ R₀ : V.obj}
variable {a₂ : issuedArena G a₀ ξ}

variable {M₁ M₂ J₂ x₁ y₁ X₁ X₂ O₁ O₂ R₂ : V.obj}
variable {s₁ : arenaSetup a₂ D i J K F A f}

variable {s₂ s₃ s₄ : turnState V} {b₂ b₃ b₄ : turnRecord V} {bit : Prop}

variable {a₄ : V.obj → turnState V} {b₅ : V.obj → turnRecord V}

theorem turnMove.read (u : turnMove a₂ D f (V.ordered s₂.code x) (V.ordered s₃.code y) bit) :
    ∃ b : turnRecord V, y = b.code ∧ turnLink a₂ D f s₂ s₃ b := by
  obtain ⟨s,t,b,v,h,e,d,_⟩ := u
  obtain ⟨rfl⟩ := turnState.inj (ordered_inj h).1
  obtain ⟨rfl⟩ := turnState.inj (ordered_inj e).1
  exact ⟨_,(ordered_inj e).2,d⟩

theorem deskSpace.line (h : deskSpace a₂ D J Z X)
    (r : deskRead V X N L R) (a : deskArrows a₂ D f X D₀ False)
    (b : deskArrows a₂ D f X D₁ True)
    (u : bitHistory V X D₀ D₁ N L R (turnOrigin a₂ D i) x y U) :
    ∃ s t, turnLine a₂ D i J f x y s t ∧ turnCodes V s t := by
  classical
  let _ : Nonempty (turnState V) := ⟨turnState.start a₂ D i⟩
  let _ : Nonempty (turnRecord V) :=
    ⟨⟨V.empty,V.empty,V.empty,V.empty,V.empty,V.empty,V.empty,V.empty,V.empty⟩⟩
  let _ : Nonempty V.obj := ⟨V.empty⟩
  have all (n) (w : V.mem n V.omega) : turnDesk a₂ D J Z (V.app U n) :=
    (h _).mp (u.1.2 _ w).1
  unfold turnDesk at all
  choose! s v k using all
  have e (n) (w : V.mem n V.omega) := (k n w).2.2
  have m (n) (w : V.mem n V.omega) :
      ∃ t : turnRecord V, v (V.succ n) = t.code ∧ turnLink a₂ D f (s n) (s (V.succ n)) t := by
    have p := V.laws.infinity.1.2 _ w
    rcases (u.2.2 n w).2 with z|z
    · have l := (b.2 _ _ (u.1.2 _ w).1 (u.1.2 _ p).1).mp z.2
      rw [e _ w,e _ p] at l
      exact l.read
    have l := (a.2 _ _ (u.1.2 _ w).1 (u.1.2 _ p).1).mp z.2
    rw [e _ w,e _ p] at l
    exact l.read
  choose! t o using m
  obtain ⟨c,g⟩ := turnCodes.ofPath (b₅:=t) u.1 e (fun n w => (o n w).1)
  have data (n) (w : V.mem n V.omega) :
      (s n).n = n ∧ MatchesWord V x (s n).x n ∧ MatchesWord V y (s n).y n := by
    have d := (u.2.2 _ w).1
    have l := (u.1.2 _ w).1
    rw [e _ w] at l
    obtain ⟨i,j,k⟩ := r.read _ _ l
    unfold recordsAt at d
    rwa [e _ w,i,j,k] at d
  refine ⟨_,_,⟨?_,fun n w => (data n w).1,fun n w => (k n w).1.1,
    fun n w => (o n w).2,fun n w => (data n w).2.1,fun n w => (data n w).2.2,g⟩,c⟩
  exact turnState.inj (ordered_inj (M:=V) ((e _ V.laws.infinity.1.1).symm.trans
    (map_at u.1 u.2.1))).1

end IU13B2.Dyadic.InternalTree.Loom
