module
public import SKColdTaggedPhysicalTranscript
public import SKColdTraceRouteOrigin

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SKCold.Current

variable {E C L : Type} [Fintype E] {r : ℕ}

def lineSrc (lineLabel : L ↪ TaggedLineKey C) (e : L) : ℤ :=
  (lineLabel e).1.1

def lineDst (lineLabel : L ↪ TaggedLineKey C) (e : L) : ℤ :=
  (lineLabel e).1.1+((lineLabel e).1.2:ℤ)

theorem RouteExplained.dropLast {X Y : Type} {src dst : X → Y} {records : List (TestLog X Y)}
    {es : List X} {e : X} (h : RouteExplained src dst records (es++[e])) :
    RouteExplained src dst records es := by
  intro i hi
  obtain ⟨q,hq,he,hpos,hpre⟩ := h i (by simpa using Nat.lt_succ_of_lt hi)
  exact ⟨q,hq,by simpa only [List.getElem_append_left hi] using he,hpos,
    by simpa only [List.take_append_of_le_length hi.le] using hpre⟩

section Actual

variable (orbit : E → Orbit r) (tag : E → C)
    (hloop : ∀ e,(orbit e).finish ≠ (orbit e).start)
    (hOT : Function.Injective (fun e => (orbit e,tag e)))
    (lineLabel : L ↪ TaggedLineKey C) (m : L → ℕ) (n : E → ℕ)
    (hL : ∀ i : actualSlots orbit tag lineLabel m n,
      ∃ e : L, lineLabel e=slotKey orbit tag lineLabel m n i)

abbrev actualLsrc := lineSrc lineLabel ∘ (actualPairedTrace orbit tag hloop hOT lineLabel m n hL).left
abbrev actualLdst := lineDst lineLabel ∘ (actualPairedTrace orbit tag hloop hOT lineLabel m n hL).left

/-- The chosen physical root path consists of actual tested upstairs labels
carrying a positive known combined current; select the first distinguishable
copy of each. Its endpoint is the actual integer-line lifted endpoint. -/
theorem actualCopyWalk_of_route {es : List E} {b : ZMod r}
    (p : LabelWalk (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) 0 es b)
    (ex : RouteExplained (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit)
      (actualRows orbit tag lineLabel m n) es) :
    Nonempty (CopyWalk
      ((actualLsrc orbit tag hloop hOT lineLabel m n hL) ∘ Sigma.fst :
        Copies (actualPairedTrace orbit tag hloop hOT lineLabel m n hL).cap → ℤ)
      ((actualLdst orbit tag hloop hOT lineLabel m n hL) ∘ Sigma.fst)
      0 (liftedEnd 0 (es.map orbit))) := by
  let D := actualPairedTrace orbit tag hloop hOT lineLabel m n hL
  let src := (lineSrc lineLabel ∘ D.left) ∘ (Sigma.fst : Copies D.cap → _)
  let dst := (lineDst lineLabel ∘ D.left) ∘ (Sigma.fst : Copies D.cap → _)
  change Nonempty (CopyWalk src dst 0 (liftedEnd 0 (es.map orbit)))
  induction p with
  | nil => exact ⟨CopyWalk.nil 0⟩
  | @snoc es u v e p he ih =>
    obtain ⟨w⟩ := ih ex.dropLast
    obtain ⟨q,hq,hl,hk,hpre⟩ := ex es.length (by simp)
    have hlabel : q.2.1=e := by simpa using hl
    have hprefix : q.1.route (sourceEnd (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) q.1 q.2.1)=es :=
      by simpa using hpre
    obtain ⟨i,hi⟩ := List.get_of_mem hq
    have hk0 : 0<D.cap i := by change 0<((actualRows orbit tag lineLabel m n).get i).2.2; rwa [hi]
    let cp := chosenCopy D.cap i hk0
    let x := liftedEnd 0 (es.map orbit)
    have hx : project r x=u := p.project_phys hloop (x := 0) (by simp [project])
    have hKey : lineLabel (D.left i)=taggedKey orbit tag q := by
      have h0 := actualLeft_key orbit tag hloop hOT lineLabel m n hL i
      change lineLabel (D.left i)=taggedKey orbit tag ((actualRows orbit tag lineLabel m n).get i) at h0
      exact h0.trans (congrArg (taggedKey orbit tag) hi)
    have hA : src cp=(orbit e).lineStart x := by
      change (lineLabel (D.left i)).1.1=_
      rw [hKey]
      change (orbit q.2.1).lineStart
        (liftedEnd 0 ((q.1.route (sourceEnd (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) q.1 q.2.1)).map orbit))=_
      rw [hprefix,hlabel]
    have hB : dst cp=(orbit e).lineStart x+((orbit e).displacement:ℤ) := by
      change (lineLabel (D.left i)).1.1+((lineLabel (D.left i)).1.2:ℤ)=_
      rw [hKey]
      change (orbit q.2.1).lineStart
        (liftedEnd 0 ((q.1.route (sourceEnd (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) q.1 q.2.1)).map orbit))+
          ((orbit q.2.1).displacement:ℤ)=_
      rw [hprefix,hlabel]
    have hf : (src cp=x ∧ dst cp=(orbit e).advance x) ∨
        (src cp=(orbit e).advance x ∧ dst cp=x) := by
      rcases he with h0|h0
      · have h1 : project r x=(orbit e).start := hx.trans h0.1.symm
        rw [hA,hB,Orbit.lineStart,Orbit.advance,if_pos h1,if_pos h1]
        exact Or.inl ⟨rfl,rfl⟩
      · have h1 : project r x≠(orbit e).start :=
          fun hr => hloop e (h0.1.trans (hx.symm.trans hr))
        rw [hA,hB,Orbit.lineStart,Orbit.advance,if_neg h1,if_neg h1]
        exact Or.inr ⟨rfl,sub_add_cancel _ _⟩
    have hEnd : liftedEnd 0 ((es++[e]).map orbit)=(orbit e).advance x := by
      rw [List.map_append,liftedEnd,List.foldl_append]
      rfl
    rw [hEnd]
    exact ⟨w.append (.step cp hf (.nil _))⟩

/-- Physical per-transcript weighted identity in the two sectors of the
line/circle cover. The line endpoint is selected by the deterministic log. -/
theorem actualTrace_weighted_cover_switch [Fintype L]
    (Coup : ℕ → C → ℝ) {b : ZMod r}
    (hB : natParity (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) n=endpointParity 0 b) :
    let D := actualPairedTrace orbit tag hloop hOT lineLabel m n hL
    let J := fun e => Coup (lineLabel e).1.2 (lineLabel e).2
    let K := fun e => Coup (orbit e).displacement (tag e)
    ∃ z : ℤ, project r z=b ∧
      D.filteredMass J K (D.source (lineSrc lineLabel) (lineDst lineLabel)
        (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) 0 (endpointParity 0 b)) =
      D.filteredMass J K (D.source (lineSrc lineLabel) (lineDst lineLabel)
        (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) (endpointParity 0 z) 0) := by
  let D := actualPairedTrace orbit tag hloop hOT lineLabel m n hL
  let J := fun e => Coup (lineLabel e).1.2 (lineLabel e).2
  let K := fun e => Coup (orbit e).displacement (tag e)
  let score := taggedScore orbit tag (embedCurrent lineLabel m) n
  let log := taggedLog orbit tag (embedCurrent lineLabel m) n
  let es := log.1.route b
  have hdom : ∀ s e, n e≤score s e := fun _ _ => Nat.le_add_left _ _
  obtain ⟨p,hp,hw⟩ := logged_root_source_reach (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit)
    n hB score hdom
  change p=es at hp
  subst p
  have hbase : b∈log.1.base.reached := by
    let s : TraceState E (ZMod r) := ⟨⟨{0},univ⟩,fun _ => []⟩
    have hs : scannedSafe (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) n univ s.base :=
      ⟨Finset.Subset.refl _,fun e he hn => False.elim (hn he)⟩
    obtain ⟨h1,h2,h3⟩ := logged_final (src := Orbit.start ∘ orbit)
      (dst := Orbit.finish ∘ orbit) (score := score) hdom
      (s := s) hs (fuel := Fintype.card E) Finset.card_univ.le
    have ha : 0∈log.1.base.reached := h1 (Finset.mem_singleton_self 0)
    by_contra hb
    obtain ⟨e,he,hpos⟩ := positive_source_exit _ (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) n ha hb hB
    have hur := fun hm => h3 ⟨e,Finset.mem_filter.mpr ⟨hm,he⟩⟩
    exact (h2.2 e (Finset.mem_univ _) hur).elim (fun hz => (Nat.ne_of_gt hpos) hz)
      (fun hh => he.elim (fun hc => hc.2 hh.2) (fun hc => hc.2 hh.1))
  have he : RouteExplained (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) log.2 es :=
    logged_initial_route_origins _ _ score _ 0 b hbase
  obtain ⟨walk⟩ := actualCopyWalk_of_route orbit tag hloop hOT lineLabel m n hL hw he
  let z := liftedEnd 0 (es.map orbit)
  have hz : project r z=b := hw.project_phys hloop (by simp [project])
  have hs0 : ∀ i, lineLabel (D.left i)=taggedKey orbit tag (log.2.get i) :=
    actualLeft_key orbit tag hloop hOT lineLabel m n hL
  have hsrc : (Orbit.start ∘ orbit) ∘ D.right =
      project r ∘ lineSrc lineLabel ∘ D.left := by
    funext i
    change (orbit (log.2.get i).2.1).start=project r ((lineLabel (D.left i)).1.1)
    rw [hs0]
    exact (taggedLog_key_reads orbit tag hloop _ n (List.get_mem _ i)).1.symm
  have hdst : (Orbit.finish ∘ orbit) ∘ D.right =
      project r ∘ lineDst lineLabel ∘ D.left := by
    funext i
    change (orbit (log.2.get i).2.1).finish =
      project r ((lineLabel (D.left i)).1.1+((lineLabel (D.left i)).1.2:ℤ))
    rw [hs0]
    exact (taggedLog_key_reads orbit tag hloop _ n (List.get_mem _ i)).2.symm
  have hJ : ∀ i, J (D.left i)=K (D.right i) := by
    intro i
    change Coup (lineLabel (D.left i)).1.2 (lineLabel (D.left i)).2 =
      Coup (orbit (log.2.get i).2.1).displacement (tag (log.2.get i).2.1)
    rw [hs0]
    rfl
  have S := D.weightedSectorSwitch J K hJ (lineSrc lineLabel) (lineDst lineLabel)
    (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) (project r) hsrc hdst walk 0 (endpointParity 0 b)
  have hb : endpointParity (0:ZMod r) b + endpointParity 0 b=0 :=
    funext fun _ => addSelf _
  have h0 : project r 0=0 := by simp [project]
  rw [h0,hz,zero_add,hb] at S
  exact ⟨z,hz,S⟩

end Actual
end SKCold.Current
end

#print axioms SKCold.Current.actualCopyWalk_of_route
#print axioms SKCold.Current.actualTrace_weighted_cover_switch
