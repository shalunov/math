import B2OrderedCollapse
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

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}

theorem compress_omega_rank (o : V.Ordinal γ) (m : V.Map f V.omega γ) :
    ∃ g, V.Map g V.omega V.omegaOne ∧ ∀ i j, V.mem i V.omega → V.mem j V.omega →
      V.mem (V.app f i) (V.app f j) → V.mem (V.app g i) (V.app g j) := by
  obtain ⟨X,x⟩ := V.cut γ (push V.omega (V.env f))
    (fun s => ∃ n, V.mem n (s 1) ∧ V.atPair (s 2) n (s 0)) (by sets16410)
  change ∀ y, V.mem y X ↔ V.mem y γ ∧ ∃ n, V.mem n V.omega ∧ V.atPair f n y at x
  have u (i) (v : V.mem i V.omega) := (x _).mpr ⟨(m.2 _ v).1,i,v,(m.2 _ v).2⟩
  have fm : V.Map f V.omega X := ⟨m.1,fun i v => ⟨u i v,(m.2 _ v).2⟩⟩
  have fo : V.Onto f V.omega X := by
    intro y v
    obtain ⟨_,i,b,l⟩ := (x _).mp v
    exact ⟨i,b,map_at m l⟩
  obtain ⟨T,G,r,t,a,b⟩ := cut_ordinal_type o (X := X) (fun _ v => ((x _).mp v).1)
  have c := ZFCModel.trans (Fragment.size_of_range r t) (Fragment.size_of_range fm fo)
  have small : V.sub T V.omegaOne := by
    rcases ord_compare V.laws.omegaOne_spec.1.1 a with v|v
    · exact v
    exact (smaller V.laws.omegaOne_spec.1 V.laws.omegaOne_spec.2.1
      (ZFCModel.trans (sub_bound (a.1 _ v)) c)).elim
  obtain ⟨_,q⟩ := V.relate V.omega V.omegaOne (push f (V.env G))
    (fun s => ∃ y, V.atPair (s 2) (s 0) y ∧ V.atPair (s 3) y (s 1)) (by sets16410)
  obtain ⟨g,k,l⟩ := select q (fun i h =>
    ⟨_,small _ (r.2 _ (u _ h)).1,_,(m.2 _ h).2,(r.2 _ (u _ h)).2⟩)
  have eq (i) (v : V.mem i V.omega) : V.app g i = V.app G (V.app f i) := by
    obtain ⟨y,p,z⟩ := l i v
    change V.atPair f i y at p
    change V.atPair G y (V.app g i) at z
    rw [map_at m p,map_at r z]
  refine ⟨g,k,fun i j p l z => ?_⟩
  rw [eq i p,eq j l]
  exact b _ _ (u i p) (u j l) z

end IU13B2.Dyadic.InternalTree.Loom
