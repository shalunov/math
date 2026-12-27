import YuFixedBoard

/-! A positive closed set has conull degree saturation. This argument
works directly in M, using recurrence relative to a prefix-free code.
It furnishes an internal countable description of the saturation as
well as open covers of its complement. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {U : Real M} {d k : N M}

theorem canonical_open (U : Real M) :
    ∃ V : Real M, (∀ w, Mark V 0 w ↔ Words U (lo w) w) ∧
      (∀ r, OpenAt V 0 r ↔ OpenAt U 0 r) ∧
      ∀ r, Exit.ClosedBody V r ↔ ¬OpenAt U 0 r := by
  let w := (Num.norm (V.root M)).hi
  obtain ⟨V,h⟩ := mark_set (fun _ w => Words U (lo w) w) (wordsD (RV.const U) w.lo w)
  have e (r : Real M) : OpenAt V 0 r ↔ OpenAt U 0 r := by
    rw [words_exact U]
    constructor
    · rintro ⟨v,g,c⟩
      exact ⟨_,v,(h _ _).mp g,c⟩
    rintro ⟨n,v,g,c⟩
    have t := (word_reads g c).2
    have z : lo v = n := by rw [← t,Cyl,lo_tab]
    exact ⟨v,(h _ _).mpr (by rwa [z]),c⟩
  refine ⟨V,h 0,e,fun r => ⟨?_,?_⟩⟩
  · intro a p
    obtain ⟨n,v,g,c⟩ := (words_exact _ _).mp p
    apply a n
    rw [Exit.Bad,(word_reads g c).2,h]
    have t : lo v = n := by rw [← (word_reads g c).2,Cyl,lo_tab]
    rwa [t]
  exact fun u n p => u ((e r).mp ⟨_,p,own _ _⟩)

def SaturatedBody (U r : Real M) :=
  ∃ s : Real M, degree r = degree s ∧ ¬OpenAt U 0 s

theorem saturation_enumeration (U r : Real M) :
    SaturatedBody U r ↔ ∃ e : N M,
      degree r = degree (Program.readout r e) ∧ ¬OpenAt U 0 (Program.readout r e) := by
  refine ⟨?_,fun ⟨_,h,w⟩ => ⟨_,h,w⟩⟩
  rintro ⟨s,h,w⟩
  obtain ⟨e,a⟩ := Finite.compile ((degree_eq r s).mp h).2
  exact ⟨e,by rw [Program.readout_exact a]; exact ⟨h,w⟩⟩

theorem saturation_full (l : k < pow d) (h : Cap U d k) :
    ∃ A B : M.obj, M.sub A (M.power M.omega) ∧ M.sub B (M.power M.omega) ∧
      (∀ r : Real M, M.mem r.v A ↔ SaturatedBody U r) ∧
      (∀ r s : Real M, degree r = degree s → (M.mem r.v A ↔ M.mem s.v A)) ∧
      (∀ r : Real M, M.mem r.v B ↔ ¬M.mem r.v A) ∧ FairNull M B := by
  have g : Region M (SaturatedBody U) := by
    intro Γ C x t
    apply D.exR
    let s := RV.view (V.last C)
    exact ((V.degree t.up).eq (V.degree s)).and (openD (RV.const _) (Num.const _) s).neg
  obtain ⟨A,p⟩ := sep (M.power M.omega) (g (RV.view (V.root _)))
  obtain ⟨B,q⟩ := sep (M.power M.omega) ((V.root M).mem (V.const A)).neg
  have a (r : Real M) : M.mem r.v A ↔ SaturatedBody U r := by
    rw [p,view_eq,and_iff_right ((M.power_spec _ _).mpr r.sub)]
  have b (r : Real M) : M.mem r.v B ↔ ¬M.mem r.v A := by
    rw [q,and_iff_right ((M.power_spec _ _).mpr r.sub)]
  refine ⟨A,B,fun z v => ((p z).mp v).1,fun z v => ((q z).mp v).1,a,?_,b,?_⟩
  · intro r s v
    rw [a,a,SaturatedBody,SaturatedBody,v]
  obtain ⟨V,_,e,c⟩ := canonical_open U
  have t : Cap V d k := cap_mono (fun r => (e r).mp) h
  obtain ⟨F,_,y,w⟩ := internal_conull V
  intro n
  obtain ⟨W,v,m⟩ := w n
  refine ⟨W,v,fun r z => m r ((y r).mpr ?_)⟩
  intro u
  obtain ⟨i,s⟩ := Exit.positive_closed_recurrence (TLe.refl V) l t u
  have j := Exit.tail_same r i
  exact (b r).mp z ((a r).mpr ⟨_,(degree_eq _ _).mpr ⟨j.2,j.1⟩,(c _).mp s⟩)

end IU8114
