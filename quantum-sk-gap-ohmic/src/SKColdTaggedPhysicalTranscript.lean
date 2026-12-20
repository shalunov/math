module
public import SKColdPairedTraceSector
public import SKColdCurrentCoverTranscript

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SKCold.Current

variable {E C L V : Type} [Fintype E] {r : ℕ}

abbrev TaggedLineKey (C : Type) := (ℤ × ℕ) × C

/-- Independent label tags may distinguish, for example, the retarded and free
nearest-neighbor rows even when their two endpoints and displacement coincide. -/
def taggedKey (orbit : E → Orbit r) (tag : E → C) (q : TestLog E (ZMod r)) :
    TaggedLineKey C := (physicalKey orbit q,tag q.2.1)

def taggedScore (orbit : E → Orbit r) (tag : E → C) (m : TaggedLineKey C → ℕ) (n : E → ℕ)
    (s : TraceState E (ZMod r)) (e : E) : ℕ :=
  m (taggedKey orbit tag (s,e,0))+n e

def taggedLog (orbit : E → Orbit r) (tag : E → C) (m : TaggedLineKey C → ℕ) (n : E → ℕ) :=
  logged (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) (taggedScore orbit tag m n)
    (Fintype.card E) (⟨⟨{0},univ⟩,fun _ => []⟩ : TraceState E (ZMod r))

theorem logged_record_value {X Y : Type} {src dst : X → Y} {score : TraceState X Y → X → ℕ}
    (fuel : ℕ) (s : TraceState X Y) {q : TestLog X Y}
    (hq : q∈ (logged src dst score fuel s).2) : score q.1 q.2.1=q.2.2 := by
  induction fuel generalizing s with
  | zero => exact False.elim (List.not_mem_nil hq)
  | succ fuel ih =>
    rw [logged] at hq
    split at hq
    · rcases List.mem_cons.mp hq with rfl|ht
      · rfl
      · exact ih _ ht
    · exact False.elim (List.not_mem_nil hq)

theorem taggedLog_replay (orbit : E → Orbit r) (tag : E → C)
    (m m' : TaggedLineKey C → ℕ) (n n' : E → ℕ)
    (h : ∀ q∈(taggedLog orbit tag m n).2, m' (taggedKey orbit tag q)+n' q.2.1=q.2.2) :
    taggedLog orbit tag m' n'=taggedLog orbit tag m n :=
  logged_congr_queries _ _ h

def logRight (qs : List (TestLog E (ZMod r)))
    (hn : (qs.map (fun q => q.2.1)).Nodup) : Fin qs.length ↪ E :=
  ⟨fun i => (qs.get i).2.1,fun {i j} h => Fin.ext
    ((hn.getElem_inj_iff (hi := by simp) (hj := by simp)).1
      (by simpa using h))⟩

theorem taggedLog_labels_nodup (orbit : E → Orbit r) (tag : E → C)
    (m : TaggedLineKey C → ℕ) (n : E → ℕ) :
    ((taggedLog orbit tag m n).2.map (fun q => q.2.1)).Nodup :=
  logged_labels_nodup _ _ _ _ _

theorem taggedLog_key_reads (orbit : E → Orbit r) (tag : E → C)
    (hloop : ∀ e,(orbit e).finish ≠ (orbit e).start)
    (m : TaggedLineKey C → ℕ) (n : E → ℕ) {q : TestLog E (ZMod r)}
    (hq : q∈(taggedLog orbit tag m n).2) :
    project r (taggedKey orbit tag q).1.1=(orbit q.2.1).start ∧
      project r ((taggedKey orbit tag q).1.1+((taggedKey orbit tag q).1.2:ℤ)) =
        (orbit q.2.1).finish := by
  exact logged_physical_key hloop _ (by
    intro v hv
    obtain rfl : v=0 := Finset.mem_singleton.mp hv
    exact LabelWalk.nil) hq

omit [Fintype E] in
theorem taggedKey_same_label {orbit : E → Orbit r} {tag : E → C}
    (hOT : Function.Injective (fun e => (orbit e,tag e)))
    {q q' : TestLog E (ZMod r)}
    (hq : project r (taggedKey orbit tag q).1.1=(orbit q.2.1).start)
    (hq' : project r (taggedKey orbit tag q').1.1=(orbit q'.2.1).start)
    (h : taggedKey orbit tag q=taggedKey orbit tag q') : q.2.1=q'.2.1 := by
  have h1 := hq.symm.trans ((congrArg (fun p : TaggedLineKey C => project r p.1.1) h).trans hq')
  have h2 : (orbit q.2.1).displacement=(orbit q'.2.1).displacement :=
    congrArg (fun p : TaggedLineKey C => p.1.2) h
  have h3 : tag q.2.1=tag q'.2.1 := congrArg Prod.snd h
  apply hOT
  apply Prod.ext _ h3
  cases e : orbit q.2.1
  cases e' : orbit q'.2.1
  simp_all

section PhysicalFiber

variable (orbit : E → Orbit r) (tag : E → C)
    (hloop : ∀ e,(orbit e).finish ≠ (orbit e).start)
    (hOT : Function.Injective (fun e => (orbit e,tag e)))
    (lineLabel : L ↪ TaggedLineKey C) (m : L → ℕ) (n : E → ℕ)

abbrev actualRows := (taggedLog orbit tag (embedCurrent lineLabel m) n).2

abbrev actualSlots := Fin (actualRows orbit tag lineLabel m n).length

def slotKey (i : actualSlots orbit tag lineLabel m n) : TaggedLineKey C :=
  taggedKey orbit tag ((actualRows orbit tag lineLabel m n).get i)

def actualRight : actualSlots orbit tag lineLabel m n ↪ E :=
  logRight _ (taggedLog_labels_nodup orbit tag _ n)

theorem actualRight_at (i : actualSlots orbit tag lineLabel m n) :
    actualRight orbit tag lineLabel m n i=((actualRows orbit tag lineLabel m n).get i).2.1 := rfl

/-- All logged keys must be in the finite original line interval. The typed
hypothesis records exactly this domain condition (available from the rD
bound for the uniform finite-range mesh). -/
def actualLeft (hL : ∀ i : actualSlots orbit tag lineLabel m n,
    ∃ e : L, lineLabel e=slotKey orbit tag lineLabel m n i) :
    actualSlots orbit tag lineLabel m n ↪ L :=
  ⟨fun i => (hL i).choose,fun {i j} h => (actualRight orbit tag lineLabel m n).injective
    (taggedKey_same_label hOT
      (taggedLog_key_reads orbit tag hloop _ n (List.get_mem _ i)).1
      (taggedLog_key_reads orbit tag hloop _ n (List.get_mem _ j)).1
      ((hL i).choose_spec.symm.trans ((congrArg lineLabel h).trans (hL j).choose_spec)))⟩

theorem actualLeft_key (hL : ∀ i : actualSlots orbit tag lineLabel m n,
    ∃ e : L, lineLabel e=slotKey orbit tag lineLabel m n i)
    (i : actualSlots orbit tag lineLabel m n) :
    lineLabel (actualLeft orbit tag hloop hOT lineLabel m n hL i)=slotKey orbit tag lineLabel m n i :=
  (hL i).choose_spec

def actualPairedTrace (hL : ∀ i : actualSlots orbit tag lineLabel m n,
    ∃ e : L, lineLabel e=slotKey orbit tag lineLabel m n i) :
    PairedTrace (actualSlots orbit tag lineLabel m n) L E :=
  ⟨actualLeft orbit tag hloop hOT lineLabel m n hL,actualRight orbit tag lineLabel m n,
    fun i => ((actualRows orbit tag lineLabel m n).get i).2.2,m,n⟩

/-- The genuine physical log fiber is exactly the set of currents with those
paired totals and those untouched current counts. All colors on matched
edges are therefore admissible, not just a subset providing a lower bound. -/
theorem actualPairedTrace_matches_iff
    (hL : ∀ i : actualSlots orbit tag lineLabel m n,
      ∃ e : L, lineLabel e=slotKey orbit tag lineLabel m n i) (m' : L → ℕ) (n' : E → ℕ) :
    let D := actualPairedTrace orbit tag hloop hOT lineLabel m n hL
    D.matches (m',n') ↔
      taggedLog orbit tag (embedCurrent lineLabel m') n' =
          taggedLog orbit tag (embedCurrent lineLabel m) n ∧
        (∀ e∉Set.range D.left, m' e=m e) ∧ (∀ e∉Set.range D.right,n' e=n e) := by
  let D := actualPairedTrace orbit tag hloop hOT lineLabel m n hL
  have eqRaw (i : actualSlots orbit tag lineLabel m n) :
      embedCurrent lineLabel m' (taggedKey orbit tag ((actualRows orbit tag lineLabel m n).get i)) =
        m' (D.left i) := by
    change embedCurrent lineLabel m' (slotKey orbit tag lineLabel m n i)=m' (D.left i)
    rw [←actualLeft_key orbit tag hloop hOT lineLabel m n hL i]
    exact slotOverlay_at lineLabel m' 0 _
  constructor
  · rintro ⟨hs,hl,hr⟩
    refine ⟨?_,hl,hr⟩
    apply taggedLog_replay
    intro q hq
    obtain ⟨i,rfl⟩ := List.get_of_mem hq
    rw [eqRaw]
    exact hs i
  · rintro ⟨hl,hm,hn⟩
    refine ⟨?_,hm,hn⟩
    intro i
    have hq : (actualRows orbit tag lineLabel m n).get i ∈
        (taggedLog orbit tag (embedCurrent lineLabel m') n').2 :=
      hl.symm ▸ List.get_mem _ _
    have h := logged_record_value _ _ hq
    change embedCurrent lineLabel m' (taggedKey orbit tag
      ((actualRows orbit tag lineLabel m n).get i)) +
      n' ((actualRows orbit tag lineLabel m n).get i).2.1 =
        ((actualRows orbit tag lineLabel m n).get i).2.2 at h
    rw [eqRaw] at h
    exact h

end PhysicalFiber
end SKCold.Current
end

#print axioms SKCold.Current.taggedLog_key_reads
#print axioms SKCold.Current.actualPairedTrace_matches_iff
