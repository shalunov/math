import IU11121RowsAllocate
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def PatternEvent (V : ZFCModel.{0}) (p S q o a : V.obj) :=
  ∀ z, V.mem z a ↔ V.mem z p ∧ ∀ A, V.mem A S → (V.mem z A ↔ V.atPair q A o)

theorem pattern_event (sig : Sigma V.toSets p d) (tests : FiniteSubset V.toSets S d) (q : V.obj) :
    ∃ a, V.mem a d ∧ PatternEvent V p S q V.one a := by
  obtain ⟨T,hT⟩ := V.cut (V.power d) (push d (push p (push q (V.env V.one))))
    (fun z => ∃ a, V.mem a (z 1) ∧ PatternEvent V (z 2) (z 0) (z 3) (z 4) a)
    (by unfold PatternEvent;sets16410)
  have read (U) : V.mem U T ↔ V.sub U d ∧ ∃ a, V.mem a d ∧ PatternEvent V p U q V.one a :=
    (hT _).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  suffices h : V.mem S T from ((read _).mp h).2
  refine finite_induction T ?_ ?_ tests
  · exact (read _).mpr ⟨fun _ m => (V.laws.empty_spec _ m).elim,_,sig.2.1,fun _ =>
      (and_iff_left_of_imp fun _ _ m => (V.laws.empty_spec _ m).elim).symm⟩
  intro U A fin mA _ h
  obtain ⟨_,a,ma,pat⟩ := (read _).mp h
  refine (read _).mpr ⟨fun _ m => ((V.adjoin_iff _ _ _).mp m).elim (fin.1 _)
    (fun e => e.symm ▸ mA),?_⟩
  have rule (z) : (V.mem z p ∧ ∀ B, V.mem B (V.adjoin U A) → (V.mem z B ↔ V.atPair q B V.one)) ↔
      V.mem z a ∧ (V.mem z A ↔ V.atPair q A V.one) := by
    rw [pat]
    constructor
    · exact fun h => ⟨⟨h.1,fun _ m => h.2 _ ((V.adjoin_iff _ _ _).mpr (.inl m))⟩,
        h.2 _ ((V.adjoin_iff _ _ _).mpr (.inr rfl))⟩
    rintro ⟨⟨mp,old⟩,new⟩
    exact ⟨mp,fun _ m => ((V.adjoin_iff _ _ _).mp m).elim (old _) (fun e => e.symm ▸ new)⟩
  by_cases yes : V.atPair q A V.one
  · refine ⟨_,inM (sigma_field sig) ma mA,fun z => ?_⟩
    rw [onM,rule,iff_true_intro yes,iff_true]
  refine ⟨_,inO (sigma_field sig) ma mA,fun z => ?_⟩
  rw [onO,rule,iff_false_intro yes,iff_false]

theorem event_pattern (V : ZFCModel.{0}) (S z : V.obj) :
    ∃ q, V.Map q S V.two ∧ ∀ A, V.mem A S → (V.mem z A ↔ V.atPair q A V.one) := by
  obtain ⟨T,hT⟩ := V.relate S V.two (push z (V.env V.one))
    (fun s => V.mem (s 2) (s 0) ↔ s 1 = s 3) (by sets16410)
  obtain ⟨q,mq,read⟩ := select hT (by
    intro A _
    by_cases mz : V.mem z A
    · exact ⟨_,(Forcing.two_iff V.laws _).mpr (.inr rfl),iff_of_true mz rfl⟩
    exact ⟨_,(Forcing.two_iff V.laws _).mpr (.inl rfl),iff_of_false mz (Forcing.one_ne V.laws).symm⟩)
  refine ⟨q,mq,fun A m => (read _ m).trans ?_⟩
  exact ⟨fun h => (show V.app q A = V.one from h) ▸ (mq.2 _ m).2,fun h => map_at mq h⟩

end
end IU11121.Spectra.FreshRows
