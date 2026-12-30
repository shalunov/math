import B2FiberWitness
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


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

include c₀ in
theorem fiberModel.forward (u : codes V n X U) (i₀ : V.mem i n)
    (h : fiberHolds V n X T U I K f p Y Y')
    (q : IU13B1.Large.project V n X Y i L) (z : IU13B1.Large.project V n T Y' i L')
    (k : fiberIndex V I K f a D) (l : fiberTuple V n X T U p a D g₀ t₀)
    (b₀ : fiberTruth V f a D g₀ L) : V.mem t₀ L' := by
  obtain ⟨g,m,e⟩ := fiberAlter.witness u l.1 q
  obtain ⟨v,r⟩ := fiberRow.make u m i₀
  obtain ⟨w,c,eq⟩ := fiberUpdate l.2.1 i₀ (c₀.value k r.1)
  refine (z _).mpr ⟨w,(h _ _ _ _ k ⟨m,c.2.1,?_⟩).mp ?_,c⟩
  · intro j j₀
    by_cases s' : j = i
    · subst j
      exact ⟨_,r,eq.symm⟩
    obtain ⟨t,tm,act⟩ := l.2.2 _ j₀
    refine ⟨t,⟨tm.1,fun _ d => (tm.2 _ d).trans ((e _ d).1.2.2 _ j₀ s')⟩,
      act.trans (c.2.2 _ j₀ s')⟩
  exact (fiberHit.congr (fun _ d => (e _ d).2)).mp b₀

theorem fiberAlter.update (u : codes V n X U) (i₀ : V.mem i n) (m : V.Map g₀ D U)
    (r₀ : V.Map r C D) (s' : V.Map u₀ C D') (m' : V.Map g₁ D' X) :
    ∃ g, V.Map g C U ∧ ∀ x, V.mem x C →
      column V n X (V.app g₀ (V.app r x)) (V.app g x) i ∧
      V.app (V.app g x) i = V.app g₁ (V.app u₀ x) := by
  obtain ⟨R,d⟩ := V.relate C U (push r (push g₀ (push u₀ (push g₁
    (push n (push X (V.env i))))))) (fun s => ∃ a b c z,
      V.atPair (s 2) (s 0) a ∧ V.atPair (s 3) a b ∧ V.atPair (s 4) (s 0) c ∧
      V.atPair (s 5) c z ∧ fiberAlter V (s 6) (s 7) b (s 1) (s 8) ∧
      V.atPair (s 1) (s 8) z) (by unfold fiberAlter; sets16410)
  change V.Rel C U R (fun x y => ∃ a b c z, V.atPair r x a ∧ V.atPair g₀ a b ∧
    V.atPair u₀ x c ∧ V.atPair g₁ c z ∧ fiberAlter V n X b y i ∧ V.atPair y i z) at d
  obtain ⟨g,t,read⟩ := select d (fun _ a => by
    have e := r₀.2 _ a
    have f' := s'.2 _ a
    have b := m.2 _ e.1
    have z := m'.2 _ f'.1
    obtain ⟨v,c,p'⟩ := fiberUpdate ((u _).mp b.1) i₀ z.1
    exact ⟨_,(u _).mpr c.2.1,_,_,_,_,e.2,b.2,f'.2,z.2,fiberAlter.iff.mpr c,
      by rw [← p']; exact (c.2.1.2 _ i₀).2⟩)
  refine ⟨g,t,?_⟩
  intro x a
  obtain ⟨_,_,_,_,z₁,z₂,z₃,z₄,c,e⟩ := read _ a
  rw [map_at r₀ z₁,map_at m z₂,map_at s' z₃,map_at m' z₄]
  exact ⟨fiberAlter.iff.mp c,map_at ((u _).mp (t.2 _ a).1) e⟩


end IU13B2.Dyadic.InternalTree.Loom
