import Directed.CommonCodes
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900

def comprehensive (D₀ : FullClass M) (f : Fn M) :=
  ∀ p q, Inside p → Inside q → PlaysII f p q → (∀ i, legal i (p i)) →
    (∀ i, offered (p i) (q i)) ∧ D₀ (covered q)

def challenge (D₀ : FullClass M) (p q : Fn M) :=
  (∀ i, legal i (p i)) ∧ ((∀ i, offered (p i) (q i)) → ¬D₀ (covered q))

theorem challengeD (a : classD D₀) : PayDef M (challenge D₀) := by
  intro Γ A _ G p q
  let i := Num.norm (V.last A)
  apply D.and
  · apply D.allN
    exact legalD i ((FnV.rd p).up.call i)
  apply D.imp
  · apply D.allN
    exact offeredD ((FnV.rd p).up.call i) ((FnV.rd q).up.call i)
  apply D.neg
  have d : Coded (fun _ => D₀) := fun _ b => a b
  apply evaluation (F:=fun _ => D₀) (Z:=fun z => covered (val M (G z))) d
    (RV.const (IU8114.sample 0))
  · intro z Γ A _ y
    exact coveredDef (FnV.fixed (fnVal _ _)) y
  exact coveredDef (FnV.rd q).up.up (RV.view (V.last _))

theorem win_full (ad : AD M) (a : classD D₀) (t : tested D₀) :
    ∃ f, Inside f ∧ comprehensive D₀ f := by
  rcases determine ad (challengeD a) with ⟨f,h,w⟩|⟨f,h,w⟩
  · have z (X) := w _ _ (ask_in h X) (answer_in h X) (plays h X)
    obtain ⟨x,e⟩ := AE.exists_mem (sampling ad h (fun X => (z X).1) t)
    exact ((z x).2 (supports _ _) e).elim
  refine ⟨f,h,fun p q u v y l => ?_⟩
  have e := w p q u v y
  exact ⟨byContradiction fun z => e ⟨l,fun k => (z k).elim⟩,
    byContradiction fun j => e ⟨l,fun _ => j⟩⟩

def blended (M : Model) (I : M.obj) (X : Real M) :=
  decodeLaw (entry M I (index (fstTape X))) (sndTape X)

theorem blendedD (M : Model) (I : M.obj) : MapD (blended M I) :=
  fun x => lawD (entryD (V.const I) (indexD (fstD x))) (sndD x)

theorem blended_at (ad : AD M) (d : Region M E) (w : law (blended M I) E) (j : N M) :
    law (decodeLaw (entry M I j)) E := by
  have h : Region M (fun x => E (blended M I x)) := fun x => d (blendedD _ _ x)
  obtain ⟨x,r,v⟩ := index_hit (fubini_out false ad h w) j
  change AE (fun y => E (blended M I (join x y))) at v
  simpa only [law,blended,fst_join,snd_join,r] using v

end Game

end Observation

end Directed
