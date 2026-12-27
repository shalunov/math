import AbsoluteValues16410

/-! Assignment adequacy and term rosters on transitive domains.
The tests require witnesses in the actual proposed sets. In particular,
testing a list of terms does not assume closure of the domain under pairing. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5200000
noncomputable section
namespace IU16410.Construct.Readback
open ZFCModel Stage
namespace U

theorem seqMem (i A : Nat) : U (fun M _ s => M.mem (s i) (seq M (s A))) := by
  have t : U (fun M _ s =>
      (∀ z, M.mem z (s i) → ∃ n, M.mem n M.omega ∧ ∃ y, M.mem y (s A) ∧ z=M.ordered n y) ∧
      ∀ n, M.mem n M.omega → ∃ y, M.mem y (s A) ∧ M.atPair (s i) n y ∧
        ∀ z, M.atPair (s i) n z → z=y) := by
    apply U.both
    · apply U.allIn;apply U.exNat;apply U.exIn;apply U.ordered
    apply U.allNat;apply U.exIn;apply U.both;apply U.atp;apply U.allAt;apply U.eq
  apply t.congr
  intro M _ _ s _
  rw [seq_iff]
  constructor
  · rintro ⟨p,q⟩
    have rel : M.Rel M.omega (s A) (s i) (M.atPair (s i)) := by
      refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
      intro z m
      obtain ⟨n,k,y,u,e⟩ := p _ m
      exact ⟨n,y,k,u,e⟩
    refine (rel.map ?_).1
    intro n k
    obtain ⟨y,m,h,e⟩ := q n k
    exact ⟨y,m,h,fun z _ l => e z l⟩
  intro m
  constructor
  · intro z h
    obtain ⟨n,k,e⟩ := m.1 z h
    exact ⟨n,k,_,(m.2 n k).1,e⟩
  exact fun n k => ⟨_,(m.2 _ k).1,(m.2 _ k).2,fun _ h => (map_at m h).symm⟩

theorem atZero (f x : Nat) : U (fun M _ s => M.ev (s f) M.empty=s x) := by
  have p : U (fun M D s => ∃ z, D z ∧ z=M.empty ∧ s x=M.ev (s f) z) := by
    apply U.some;apply U.both;apply U.zero;apply U.ev
  exact p.congr fun _ _ h _ _ =>
    ⟨fun ⟨_,_,rfl,e⟩ => e.symm,fun e => ⟨_,h.zero,rfl,e.symm⟩⟩

theorem adequate (A S : Nat) : U (fun M _ s => Adequate M (s A) (s S)) := by
  unfold Adequate Sets.sub
  apply U.both
  · apply U.allIn;apply U.seqMem
  apply U.both
  · apply U.allIn;apply U.exIn;apply U.atZero
  apply U.allIn;apply U.allIn;apply U.exIn;apply U.both
  · apply U.shiftG
  apply U.atZero

theorem taggedVar (t i : Nat) : U (fun M _ s => s t=M.ordered M.empty (s i)) := by
  have p : U (fun M D s => ∃ z, D z ∧ z=M.empty ∧ s t=M.ordered z (s i)) := by
    apply U.some;apply U.both;apply U.zero;apply U.ordered
  exact p.congr fun _ _ h _ _ =>
    ⟨fun ⟨_,_,rfl,e⟩ => e,fun e => ⟨_,h.zero,rfl,e⟩⟩

theorem taggedPar (t i : Nat) : U (fun M _ s => s t=M.ordered M.one (s i)) := by
  have p : U (fun M D s => ∃ z, D z ∧ ∃ w, D w ∧ z=M.empty ∧
      w=M.succ z ∧ s t=M.ordered w (s i)) := by
    apply U.some;apply U.some;apply U.both;apply U.zero;apply U.both;apply U.succ;apply U.ordered
  exact p.congr fun M _ h _ _ =>
    ⟨fun ⟨_,_,_,_,rfl,rfl,e⟩ => e,
      fun e => ⟨_,h.zero,_,h.down h.nat (M.laws.infinity.1.2 _ M.laws.infinity.1.1),rfl,rfl,e⟩⟩

theorem termMem (t A : Nat) : U (fun M _ s => M.mem (s t) (terms M (s A))) := by
  have p : U (fun M _ s =>
      (∃ n, M.mem n M.omega ∧ s t=M.ordered M.empty n) ∨
      ∃ x, M.mem x (s A) ∧ s t=M.ordered M.one x) := by
    apply U.either
    · apply U.exNat;apply U.taggedVar
    apply U.exIn;apply U.taggedPar
  exact p.congr fun M _ _ _ _ => (terms_iff M _ _).symm

theorem termsG (z A : Nat) : U (fun M _ s => s z=terms M (s A)) := by
  have p : U (fun M _ s =>
      (∀ t, M.mem t (s z) → M.mem t (terms M (s A))) ∧
      (∀ n, M.mem n M.omega → ∃ t, M.mem t (s z) ∧ t=M.ordered M.empty n) ∧
      ∀ x, M.mem x (s A) → ∃ t, M.mem t (s z) ∧ t=M.ordered M.one x) := by
    apply U.both
    · apply U.allIn;apply U.termMem
    apply U.both
    · apply U.allNat;apply U.exIn;apply U.taggedVar
    apply U.allIn;apply U.exIn;apply U.taggedPar
  apply p.congr
  intro M _ _ s _
  constructor
  · rintro ⟨a,b,c⟩
    refine M.laws.ext _ _ fun x => ⟨a x,?_⟩
    intro m
    rcases (terms_iff _ _ _).mp m with ⟨n,h,rfl⟩|⟨y,h,rfl⟩
    · obtain ⟨_,k,rfl⟩ := b n h
      exact k
    obtain ⟨_,k,rfl⟩ := c y h
    exact k
  intro e
  rw [e]
  exact ⟨fun _ h => h,fun _ h => ⟨_,var_mem _ h,rfl⟩,fun _ h => ⟨_,par_mem h,rfl⟩⟩

end U

theorem terms_inL {M : ZFCModel.{0}} {A : M.obj} (a : InL M A) : InL M (terms M A) := by
  have h : ∀ x, M.mem x (terms M A) → InL M x := by
    intro x m
    rcases (terms_iff _ _ _).mp m with ⟨n,k,rfl⟩|⟨y,k,rfl⟩
    · exact (Test.ordPair M (emptyL M) ⟨n,inL_down (omegaL M).2 k⟩).2
    exact (Test.ordPair M (sucL M (emptyL M)) ⟨y,inL_down a k⟩).2
  obtain ⟨p,e⟩ := U.termMem 0 1
  refine class_set h p (fun _ => A) (fun _ => a) ?_
  intro x hx
  have d : ∀ i, InL M (push x (fun _ => A) i) := by
    rintro (_|_)
    · exact hx
    exact a
  exact (e M _ (universeL M) _ d).symm.trans (truthL M _ _)

end IU16410.Construct.Readback
