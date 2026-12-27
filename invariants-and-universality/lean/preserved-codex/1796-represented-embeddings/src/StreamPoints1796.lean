import ComposeGraphs1796

/-! A bounded set of names for completion representatives. Every point
has a representative. Equivalent names give the same limit. -/
noncomputable section
namespace IU1796
open Filter Topology EastonBV EastonBV.Name IU1631 IU1794.Extension UniformSpace
open FixedCardinal.SectionHost
universe u v
attribute [local instance] realSpace restricted codedSpace

abbrev Row := NatU.{u} × Label.{u}
def rows : W.{u} := .sup (Row.{u} → C.{u}) collect (fun _ => ⊤)

variable {M : Hull.{u}} {G : Generic M C.{u}} {F : Subfield ℝ}
    {D : Type v} [NormedAddCommGroup D] [NormedSpace ℚ D]

def StreamPoint (P : IU1796.Presentation G Label.{u} D) (x : Completion D) (z : W.{u}) : Prop :=
  ∃ (a : ℕ → Trace M Label.{u}) (f : Row.{u} → C.{u}), Has M f ∧ Same G z (collect f) ∧
    (∀ i : Trace M Row.{u}, G.holds (f i.val) ↔ (a i.val.1.down).val = i.val.2) ∧
    Tendsto (P.atLabel ∘ a) atTop (𝓝 x)

lemma stream_mem {P : IU1796.Presentation G Label.{u} D} {x : Completion D} {z : W.{u}}
    (e : StreamPoint P x z) : In G z rows := by
  obtain ⟨_,f,_,h,_⟩ := e
  exact G.mono (le_iSup_of_le f (le_inf le_top le_rfl)) h

theorem stream_unique {P : IU1796.Presentation G Label.{u} D} {x y : Completion D} {z w : W.{u}}
    (prod : ∀ a : NatU.{u}, ∀ i : Label.{u}, Has M (a,i) ↔ Has M a ∧ Has M i)
    (nums : ∀ n : ℕ, Has M (ULift.up.{u} n))
    (e : Same G z w) (p : StreamPoint P x z) (q : StreamPoint P y w) : x = y := by
  obtain ⟨a,f,_,hz,r,t⟩ := p
  obtain ⟨b,g,_,hw,s,u⟩ := q
  have eq := hz.symm.trans (e.trans hw)
  have h : b = a := by
    funext n
    let i : Trace M Row.{u} :=
      ⟨(⟨n⟩,(a n).val),(prod _ _).mpr ⟨nums n,(a n).property⟩⟩
    apply Subtype.ext
    apply (s i).mp
    rw [← collect_at g i.val]
    apply In.move _ (reflexive _ _) eq
    rw [In,collect_at]
    exact (r i).mpr rfl
  rw [h] at u
  exact tendsto_nhds_unique t u

def StreamExtent (G : Generic M C.{u}) : Prop :=
  Own M rows ∧
  ∀ (D : Type v) [NormedAddCommGroup D] [NormedSpace ℚ D]
    (P : IU1796.Presentation G Label.{u} D),
    (∀ (x y : Completion D) (z w : W.{u}), Same G z w →
      StreamPoint P x z → StreamPoint P y w → x = y) ∧
    ∀ (F : Subfield ℝ) (S : Submodule F (Completion D)), Completes P S →
      ∀ x : S, ∃ z, Own M z ∧ StreamPoint P x.val z

theorem stream_extent :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, StreamExtent.{u,v} G := by
  filter_upwards [own rows.{u},tables (B := C.{u}) Row.{u},diagonalS fun f : Row.{u} → C.{u} =>
    own (collect f),product_slots NatU.{u} Label.{u},countably fun n : ℕ => has (ULift.up.{u} n)]
    with M o m c p n G
  refine ⟨o,fun D _ _ P => ⟨fun _ _ _ _ => stream_unique p n,?_⟩⟩
  intro F S h x
  obtain ⟨a,ha,t⟩ := (h.1 _).mp x.property
  obtain ⟨f,hf,r⟩ := (m G _).mpr ha
  exact ⟨_,c f hf,a,f,hf,reflexive _ _,r,t⟩

end IU1796
