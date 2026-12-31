import Predecessor.ModelMeeting
import Predecessor.ModelSamples
import Predecessor.ModelDegrees

/-! Use the definable union of successful sample pieces, not an ambient
sequence choosing witnesses for every number of the model. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal.Shifted (AE NearFull dense_cylinder random_ae)
open FirstJump.Prescribed.Internal (OneGeneric)
noncomputable section
namespace LeastPred.Internal
open Classical Computes
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A G R V Z X Y : Real M} {i j k e w : N M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800

variable {ok : N M → N M → Prop} {U : N M → N M → N M}
  {T : N M → N M → Real M → Prop}

def committed (ok : N M → N M → Prop) (U : N M → N M → N M) (i : N M) (x : Real M) :=
  ∃ j, ok i j ∧ InCyl x (U i j)

def hits (ok : N M → N M → Prop) (U : N M → N M → N M)
    (T : N M → N M → Real M → Prop) (G : Real M) (i : N M) (x : Real M) :=
  ∃ j, ok i j ∧ InCyl G (U i j) ∧ T i j x

def EffectiveOpen (A : Real M) (P : Real M → Prop) :=
  ∃ p W j, Computes (bit A) p ∧ Enumerates p W ∧ ∀ x, P x ↔ OpenAt W j x

theorem meet_searches (g : OneGeneric A G)
    (op : ∀ n, EffectiveOpen A (committed ok U n))
    (near : ∀ n t, InCyl G t → ∃ j, ok n j ∧ ∀ x, InCyl x (U n j) → InCyl x t) :
    ∀ n, committed ok U n G := by
  intro n
  obtain ⟨p,B,j,f,l,v⟩ := op n
  apply (v G).mpr
  apply meet_open g f l
  intro k
  obtain ⟨b,q,r⟩ := near n (Cyl G k) (own G k)
  exact ⟨_,agreeCyl (r _ (sample_mem _)),(v _).mp ⟨b,q,sample_mem _⟩⟩

theorem readout (ad : AD M) (g : OneGeneric A G) (h : NearFull (failure A G e) w)
    (op : ∀ n, EffectiveOpen A (committed ok U n))
    (near : ∀ n t, InCyl G t → ∃ j, ok n j ∧ ∀ x, InCyl x (U n j) → InCyl x t)
    (d : ChoiceDef M (hits ok U T G))
    (mass : ∀ n j, ok n j → Region M (T n j) ∧ Large w (T n j)) :
    ∃ R V Z, Fails A G R (lo e) (lo (hi e)) (hi (hi e)) V Z ∧
      ∀ i, ∃ n, i ≤ n ∧ ∃ j, ok n j ∧ InCyl G (U n j) ∧ T n j R := by
  have big : ∀ i, ∃ L, Region M L ∧ Large w L ∧ ∀ x, L x → hits ok U T G i x := by
    intro i
    obtain ⟨j,z,c⟩ := meet_searches g op near i
    exact ⟨T i j,(mass i j z).1,(mass i j z).2,fun _ u => ⟨j,z,c,u⟩⟩
  obtain ⟨R,⟨V,Z,y⟩,b⟩ := limsup_from_subsets ad (fun x => failureD A G (Num.const e) x) h d big
  exact ⟨R,V,Z,y,b⟩

theorem localized_counterexample (ad : AD M) (h : ¬AE (fun R => Recovers A G R ∧
    Least (M:=M) (degree A) (degree (input A G R)) (degree (join A G)))) :
    ∃ e w, NearFull (failure A G e) w :=
  localize ad fun p => h (simultaneous_least p)

end LeastPred.Internal
