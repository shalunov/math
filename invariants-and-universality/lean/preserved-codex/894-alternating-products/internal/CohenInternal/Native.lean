import CohenInternal.Open
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R V Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

def stream (B : Real M) (p : Op M) (i : N M) :=
  if Cert B p (lo i) (lo (hi i)) (hi (hi i)) then cp 1 (hi (hi i)) else 0

theorem stream_pc (B : Real M) (p : Op M) : Computes (bit B) (stream B p) :=
  (cert_check B p).choose ((kon 1).pair ident.right.right) (kon 0)

theorem stream_spec (h : Enumerates (stream B p) W) (i : N M) (R : Real M) :
    OpenAt W i R ↔ Hits p (graph (join B R)) i := by
  rw [cert_spec]
  constructor
  · rintro ⟨w,m,c⟩
    obtain ⟨t,u⟩ := (h _ _).mp m
    simp only [stream,lo_cp,hi_cp] at u
    split at u
    · rename_i g
      obtain rfl := (cp_inj u).2
      exact ⟨_,_,g,c⟩
    exact (tagged_ne _ u).elim
  rintro ⟨t,w,m,c⟩
  refine ⟨w,(h _ _).mpr ⟨cp t w,?_⟩,c⟩
  simp only [stream,lo_cp,hi_cp,ite_eq_left m]

/-- A single internal oracle enumeration for all entries of a positive test. -/
theorem test_native (B : Real M) (h : Test P) :
    ∃ f W, Computes (bit B) f ∧ Enumerates f W ∧
      ∀ i R, P i (graph (join B R)) ↔ OpenAt W i R := by
  obtain ⟨p,u⟩ := h
  obtain ⟨W,v⟩ := represents (stream_pc B p).1
  exact ⟨_,_,stream_pc B p,v,fun i R => (u _ _).trans (stream_spec v i R).symm⟩

/-- Effective Pi-three sets, with every index quantified in the given model. -/
def PiThree (B : Real M) (E : Real M → Prop) :=
  ∃ f W, Computes (bit B) f ∧ Enumerates f W ∧
    ∀ r, E r ↔ ∀ i, ∃ j, ¬OpenAt W (cp i j) r

def WeakThree (B r : Real M) :=
  ∀ E, PiThree B E → (∀ k, Thin E k) → ¬ E r

def Two (P : N M → Real M → Prop) :=
  ∃ U : N M → Real M → Prop, Test U ∧
    ∀ i X, P i (graph X) ↔ ∃ j, ¬ U (cp i j) (graph X)

def Three (S : Real M → Prop) :=
  ∃ P : N M → Real M → Prop, Two P ∧ ∀ X, S (graph X) ↔ ∀ i, P i (graph X)

theorem native_three {E : Real M → Prop} (u : Three E) (B : Real M) :
    PiThree B (fun r => E (graph (join B r))) := by
  obtain ⟨P,⟨U,h,k⟩,s⟩ := u
  obtain ⟨f,W,g,t,v⟩ := test_native B h
  refine ⟨f,W,g,t,?_⟩
  intro r
  simp only [s,k,v]

theorem WeakThree.of_cover {E : Real M → Prop} (w : WeakThree B R) (u : Three E)
    (k : ∀ i, Thin (fun r => E (graph (join B r))) i) : ¬ E (graph (join B R)) :=
  w _ (native_three u B) k

end CohenWords.Internal
