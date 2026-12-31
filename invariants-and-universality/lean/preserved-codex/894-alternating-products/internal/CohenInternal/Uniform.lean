import CohenInternal.Suffix
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

def atTest (p : Op M) (A V : Real M) := run p (graph (join A V))

def trialListing (p : Op M) (X : Real M) (i : N M) :=
  if Fires p (graph X) (cp (lo i) (lo (hi i))) (hi (hi i)) then cp 1 (lo (hi i)) else 0

theorem trialPC (p : Op M) (X : Real M) : Computes (bit X) (trialListing p X) := by
  have f := (ident (o:=bit X)).left.pair ident.right.left |>.pair ident.right.right
  have u := (lift (o:=bit X) p.asks).ap f
  have v := (u.ap ident.left).look ident.right
  have c : Check (bit X)
      (fun i => Fires p (graph X) (cp (lo i) (lo (hi i))) (hi (hi i))) := by
    simp only [Fires,Shows,graph_spec]
    exact ((show Check (bit X) p.live from lift p.test).pre f).both
      (checkEvery (T:=fun i j => bit X (lo (look (p.need (cp
        (cp (lo i) (lo (hi i))) (hi (hi i)))) j)) = hi (look
        (p.need (cp (cp (lo i) (lo (hi i))) (hi (hi i)))) j))
        (Check.eq ((Computes.self (bitIn X)).ap v.left) v.right) u.left)
  exact c.choose ((kon 1).pair ident.right.left) (kon 0)

theorem trialEnumerates (p : Op M) (X : Real M) :
    Enumerates (trialListing p X) (run p (graph X)) := by
  intro i w
  rw [Mark,← bit_one,run_spec]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨cp w t,by simp only [trialListing,lo_cp,hi_cp,ite_eq_left h]⟩
  rintro ⟨t,u⟩
  simp only [trialListing,lo_cp,hi_cp] at u
  split at u
  · rename_i h
    obtain rfl := (cp_inj u).2
    exact ⟨_,h⟩
  exact (tagged_ne _ u).elim

def Paid (A : Real M) (p : Op M) := ∀ V, Budget (atTest p A V)

theorem Paid.avoids (h : Paid A p) (m : MartinLof (join A X) Y) :
    ∃ j, ¬ OpenAt (atTest p A X) j Y :=
  m _ _ (trialPC p (join A X)) (trialEnumerates _ _) (h X)

/-- The fixed-index failure is large before choosing the level of any test. -/
theorem fixed_cat (ad : AD M) (f : ¬CatFull A W n) :
    ∃ e, ¬OverCat W n (fun T g => ¬CatFailure e A (bank A T n n) g) := by
  apply not_forall.mp
  intro h
  have d : CatFamily M (fun e T g => ¬CatFailure e A (bank A T n n) g) :=
    fun i t g => (catFailureD i (RV.const _) (banksD A n t (Num.const n)) g).neg
  exact f ((OverCat.countable ad d h).mono fun _ _ => (category_iff _ _ _).mpr)

theorem fixed_mix (ad : AD M) (f : ¬MixFull A W n) :
    ∃ e, ¬OverMix W n (fun T g r => ¬MixFailure e A (bank A T n n) g r) := by
  apply not_forall.mp
  intro h
  have d : MixFamily M (fun e T g r => ¬MixFailure e A (bank A T n n) g r) :=
    fun i t g r => (mixFailureD i (RV.const _) (banksD A n t (Num.const n)) g r).neg
  exact f ((OverMix.countable ad d h).mono fun _ _ _ => (mixed_iff _ _ _ _).mpr)

end CohenWords.Internal
