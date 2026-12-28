import ExactNames

/-! The shared-model application. The two outstanding facts on the family's
own extensions are precisely the two conjuncts from the §17.7.2 producer.
This file does not supply that producer. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
universe u
namespace ClosedSites.Shared
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Model
open scoped Classical
variable {M D L V S T E J a b i j k r x y z f g X Y : ZFSet.{u}} {δ : Ordinal.{u}}
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open Ordinal Order
local notation "Ω" => ord ω
variable {α β : Ordinal.{u}} {C : Set (Set.Iic δ)}

variable {J₀ : ZFSet.{u}}

def NativeMinima (N L V J : ZFSet.{u}) (S : Input M (ord δ)) : Prop :=
  Values N L V J (decode S) ∧ spectrum N L V δ = accumulation (decode S)

def FamilyConclusion (B : GroundZF M) (L V a b T E : ZFSet.{u})
    (P : Input M (ord δ) → InternalForcing M) (G : ∀ S, Set (P S).Conditions) : Prop :=
  let N := fun S => extension (P S) (G S)
  let J := fun S : Input M (ord δ) => selected (ord δ) L T S.val
  (∀ S, Preserves M (N S) ∧ Scale (N S) (ord δ) L V ∧
    Table (N S) (ord δ) L V S.val T E (J S) ∧
    Parameters B (P S) (G S) (ord δ) L a b V S.val T E (J S) ∧ Reads (P S) B (G S) ∧
    NativeMinima (N S) L V (J S) S ∧
    ∀ i : Set.Iic δ, Old B (P S) (G S) (initialUnion L V i.val)) ∧
  (∀ C : Set (Set.Iic δ), GroundClosed M C →
    ∃ F : System C, ∃ S : Input M (ord δ), S.val = siteSet (unionSites F) ∧
      CodedSystem M F ∧ LadderNames B (P S) (G S) F ∧ spectrum (N S) L V δ = C) ∧
  ∀ C : Set (Set.Iic δ),
    (∃ S, spectrum (N S) L V δ = C) ↔
      closedSet C ∈ M ∧ IsClosed C ∧
        ∀ i ∈ C, ¬ AccPt i (Filter.principal C) → Cof M (ord i.val) Ω

theorem apply_shared (B : GroundZF M) (hyp : Hyp M (ord δ) L)
    (d : Data M (ord δ) L V T E J₀ X Y)
    (ix : IndexData M L a b) (wide : Wide b L V)
    (P : Input M (ord δ) → InternalForcing M) (G : ∀ S, Set (P S).Conditions)
    (gen : ∀ S, Generic (P S) (G S))
    (safe : ∀ S, ¬ Forbidden B (P S) (G S))
    (shown : ∀ S, Display (extension (P S) (G S)) (ord δ) V (selected (ord δ) L T S.val)) :
    FamilyConclusion B L V a b T E P G := by
  let N := fun S => extension (P S) (G S)
  have index := ix.bound d.space d.bound wide
  have all (S) := consume B (gen S) hyp d.values d.scale index (data_table d S) (safe S) (shown S)
  have eq (S) : spectrum (N S) L V δ = accumulation (decode S) := (all S).2.2.2.2.2
  have ground : Row M δ L V := ⟨d.space,d.dom,d.bound,d.ordinal,d.values,d.scale⟩
  refine ⟨?_,?_,?_⟩
  · intro S
    obtain ⟨safe',scale,tab,reads,values,hit⟩ := all S
    rw [exact_sites] at tab
    exact ⟨safe',scale,tab,names_read B (gen S) d ix S,reads,
      ⟨values,hit⟩,fun i => old B (gen S) (ground.cut_mem i.property)⟩
  · intro C h
    obtain ⟨F,m⟩ := collect_ladders d.space hyp d.scale h
    let S := from_ladders d.space d.dom F m.1
    refine ⟨F,S,rfl,m,read_ladders B (gen S) d.dom h F m,?_⟩
    exact (eq S).trans ((congrArg accumulation (decoded_union d.space d.dom F m.1)).trans
      (reconstruct (admissible d.space (code_mem d.space d.dom (width hyp d.scale)) h) F))
  · intro C
    refine (show (∃ S, spectrum (N S) L V δ = C) ↔ ∃ S, accumulation (decode S) = C from
      exists_congr fun S => by rw [eq]).trans ((ground_characterization hyp d C).trans ?_)
    exact and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h i hi iso => h ⟨i,hi,iso⟩,fun h p => h _ p.property.1 p.property.2⟩

/-- The same application using native bank products and whatever selection
tables were obtained by the producer. No re-generating the tables or changing
conditions in the family is needed. -/
theorem apply_bank (B : GroundZF M) (hyp : Hyp M (ord δ) L)
    (d : Data M (ord δ) L V T E J₀ X Y) (ix : IndexData M L a b) (wide : Wide b L V)
    {U A R : Input M (ord δ) → ZFSet.{u}}
    (K : ∀ S : Input M (ord δ), Bank M (ord δ) (U S) (A S) (R S))
    (G : ∀ S, Set (K S).forcing.Conditions)
    (gen : ∀ S, Generic (K S).forcing (G S))
    {T' E' J' : Input M (ord δ) → ZFSet.{u}}
    (t : ∀ S, Table M (ord δ) L V S.val (T' S) (E' S) (J' S))
    (safe : ∀ S, ¬ Forbidden B (K S).forcing (G S))
    (shown : ∀ S, Display (extension (K S).forcing (G S)) (ord δ) V (J' S)) :
    FamilyConclusion B L V a b T E (fun S => (K S).forcing) G := by
  refine apply_shared B hyp d ix wide (fun S => (K S).forcing) G gen safe ?_
  intro S
  rw [(tables_equal d.scale (ground_table d S) (t S)).2.2]
  exact shown S

end ClosedSites.Shared
end
