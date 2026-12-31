import CohenInternal.Uniform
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

theorem Output.unique (c : Output e B X) (d : Output e B Y) : X = Y := by
  have h : graph X = graph Y := c.symm.trans d
  apply Real.by_bit
  intro i
  apply (graph_pair X i (bit Y i)).mp
  rw [h]
  exact (graph_pair _ _ _).mpr rfl

def Seen (p : Op M) (e w : N M) (A B : Real M) (j : N M) :=
  ∃ V S, Output e B V ∧ Output w B S ∧ OpenAt (atTest p A V) j S

theorem seen_iff (p : Op M) (A : Real M) (j : N M) (a : Output e B X) (b : Output w B Y) :
    Seen p e w A B j ↔ OpenAt (atTest p A X) j Y := by
  constructor
  · rintro ⟨V,S,f,g,h⟩
    rwa [a.unique f,b.unique g]
  exact fun h => ⟨X,Y,a,b,h⟩

theorem seenD {x : Γ → Real M} (p : Op M) (e w : N M) (A : Real M)
    (b : RV C x) (j : Num C J) :
    D C (fun z => Seen p e w A (x z) (J z)) := by
  apply D.exR;apply D.exR
  let v := (RV.view (V.last C)).up
  let s := RV.view (V.last C.up)
  apply D.and (outputD (Num.const _) b.up.up v)
  apply D.and (outputD (Num.const _) b.up.up s)
  exact openD (Listing.runD p (Listing.graphD ((RV.const _).join v))) j.up.up s

def CatMiss (p : Op M) (e j : N M) (A B G : Real M) :=
  CatFailure e A B G ∧ ¬ Seen p (lo e) (hi e) A (join B G) j

def MixMiss (p : Op M) (e j : N M) (A B G R : Real M) :=
  MixFailure e A B G R ∧
    ¬ Seen p (lo (hi e)) (lo (hi (hi e))) A (join (join B G) R) j

theorem catMiss_family (p : Op M) (e : N M) (A : Real M) (n : N M) :
    CatFamily M (fun j T g => ¬CatMiss p e j A (bank A T n n) g) := by
  intro Γ C I F X j t g
  let b := banksD A n t (Num.const n)
  exact ((catFailureD (Num.const e) (RV.const A) b g).and
    (seenD p _ _ A (b.join g) j).neg).neg

theorem mixMiss_family (p : Op M) (e : N M) (A : Real M) (n : N M) :
    MixFamily M (fun j T g r => ¬MixMiss p e j A (bank A T n n) g r) := by
  intro Γ C I F X Z j t g r
  let b := banksD A n t (Num.const n)
  exact ((mixFailureD (Num.const e) (RV.const A) b g r).and
    (seenD p _ _ A ((b.join g).join r) j).neg).neg

/-- The index is fixed before the test. The level is fixed before any localization. -/
theorem cat_avoidance (ad : AD M) (f : ¬CatFull A W n) :
    ∃ e, ∀ p : Op M, Paid A p →
      ∃ j, ¬OverCat W n (fun T g => ¬CatMiss p e j A (bank A T n n) g) := by
  obtain ⟨e,u⟩ := fixed_cat ad f
  refine ⟨e,fun p v => not_forall.mp fun h => u ?_⟩
  apply (OverCat.countable ad (catMiss_family p e A n) h).mono
  intro T G b a
  obtain ⟨V,S,o,q,m,_⟩ := a
  obtain ⟨j,d⟩ := v.avoids m
  exact b j ⟨⟨V,S,o,q,m,by assumption⟩,mt (seen_iff p A j o q).mp d⟩

theorem mix_avoidance (ad : AD M) (f : ¬MixFull A W n) :
    ∃ e, ∀ p : Op M, Paid A p →
      ∃ j, ¬OverMix W n (fun T g r => ¬MixMiss p e j A (bank A T n n) g r) := by
  obtain ⟨e,u⟩ := fixed_mix ad f
  refine ⟨e,fun p v => not_forall.mp fun h => u ?_⟩
  apply (OverMix.countable ad (mixMiss_family p e A n) h).mono
  intro T G R b a
  obtain ⟨Z,V,S,z,t,o,q,m,y,l⟩ := a
  obtain ⟨j,d⟩ := v.avoids m
  exact b j ⟨⟨Z,V,S,z,t,o,q,m,y,l⟩,mt (seen_iff p A j o q).mp d⟩

end CohenWords.Internal
