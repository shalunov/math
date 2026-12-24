import IUEndExactControlledHaar

open Set Function Ordinal Order MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Transport.SimultaneousImprovement
noncomputable section
universe u

def endUniversal_markerEntry {a : Ordinal.{u}} {r : Rank a} (S : Shape r) (b : Bool) : S.Entry :=
  match S with
  | .base _ => fun _=>false
  | .successor _ _ _ => fun n=>if n=0 then b else false
  | .limit _ _ _ => fun _=>0

theorem endUniversal_markerEntry_compares {a : Ordinal.{u}} {r : Rank a} (S : Shape r)
    (successor : ∃ p,p+1=r.1)
    (prev : ∀ _q : Before r,ℕ→ℕ→Prop) (b c : Bool) (i j : ℕ)
    (h : shapeEq S prev (endUniversal_markerEntry S b) (endUniversal_markerEntry S c) i j) :
    b=c := by
  cases S with
  | base hr =>
    obtain ⟨p,hp⟩ := successor
    rw [hr] at hp
    have hn : 0 < p+1 := by simpa only [Order.succ_eq_add_one] using zero_le.trans_lt (Order.lt_succ p)
    exact (not_lt_zero (hp ▸ hn)).elim
  | limit hl _ _ =>
    obtain ⟨p,hp⟩ := successor
    exact (hl.succ_ne p (by simpa only [Order.succ_eq_add_one] using hp)).elim
  | successor p hr parent =>
    cases b <;> cases c
    · rfl
    · have hh := h.1.2 0 (by rfl)
      obtain ⟨n,hn,_⟩ := hh
      simp [endUniversal_markerEntry] at hn
    · have hh := h.1.1 0 (by rfl)
      obtain ⟨n,hn,_⟩ := hh
      simp [endUniversal_markerEntry] at hn
    · rfl

def endUniversal_rawMarker {a : Ordinal.{u}} (D : DiagramSpec a) (r : ℕ→Rank a)
    (b : FairTape) (s : Rank a) (m : ℕ) : (D.shape s).Entry :=
  if h : ∃ n,r n=s then endUniversal_markerEntry (D.shape s) (b (Nat.find h))
  else diagramDefault D s m

theorem endUniversal_rawMarker_measurable {a : Ordinal.{u}} (D : DiagramSpec a) (r : ℕ→Rank a)
    (hc : Countable (Rank a)) : Measurable (endUniversal_rawMarker D r) := by
  let _ : Countable (Rank a) := hc
  refine measurable_pi_iff.2 fun s=>measurable_pi_iff.2 fun m=>?_
  by_cases h : ∃ n,r n=s
  · simpa only [endUniversal_rawMarker,dite_eq_left h,Function.comp_def] using
      ((measurable_of_countable (endUniversal_markerEntry (D.shape s))).comp (measurable_pi_apply (Nat.find h)))
  · simpa only [endUniversal_rawMarker,dite_eq_right h] using
      (measurable_const : Measurable (fun _ : FairTape => diagramDefault D s m))

theorem endUniversal_rawMarker_at {a : Ordinal.{u}} (D : DiagramSpec a) (r : ℕ→Rank a)
    (inj : Injective r) (b : FairTape) (n m : ℕ) :
    endUniversal_rawMarker D r b (r n) m=endUniversal_markerEntry (D.shape (r n)) (b n) := by
  have h : ∃ i,r i=r n := ⟨n,rfl⟩
  have e : Nat.find h=n := inj (Nat.find_spec h)
  simp only [endUniversal_rawMarker,dite_eq_left h,e]

/-- Literal marker tracks in the whole printed raw carrier. No
restriction to injective entries is made here. At any predecessor
rank with a successor shape, the actual empty/singleton distinction
is independent of all parent addresses. -/
theorem endUniversal_rawMarker_exact_prefix {a : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (D : DiagramSpec a) (r : ℕ→Rank a) (inj : Injective r)
    (succ : ∀ n,∃ p,p+1=(r n).1) (s : Ordinal.{u}) (b c : FairTape) :
    Prefix D s (endUniversal_rawMarker D r b) (endUniversal_rawMarker D r c) ↔
      ∀ n,(r n).1<s→b n=c n := by
  let x := endUniversal_rawMarker D r b
  let y := endUniversal_rawMarker D r c
  constructor
  · intro h n hn
    obtain ⟨m,hm⟩ := (h (r n) hn).1 0
    have hh := (vertexEq_unfold D x y (r n) 0 m).mp hm
    dsimp only [x,y] at hh
    rw [endUniversal_rawMarker_at D r inj,endUniversal_rawMarker_at D r inj] at hh
    exact endUniversal_markerEntry_compares _ (succ n) _ _ _ _ _ hh
  · intro h
    have agree (t : Rank a) (ht : t.1<s) : x t=y t := by
      funext m
      by_cases hr : ∃ n,r n=t
      · obtain ⟨n,rfl⟩ := hr
        dsimp only [x,y]
        rw [endUniversal_rawMarker_at D r inj,endUniversal_rawMarker_at D r inj,h n ht]
      · simp [x,y,endUniversal_rawMarker,hr]
    intro t ht
    have refl (m : ℕ) : vertexEq D x y t m m :=
      (vertexEq_dependsOnPrefix D x y x x t (fun _ _=>rfl)
        (fun u hu=>(agree u (hu.trans_lt ht)).symm) m m).mpr
        ((readsFullVertex L hc D t).equivalence.refl (x,m))
    exact ⟨fun n=>⟨n,refl n⟩,fun n=>⟨n,refl n⟩⟩

#print axioms endUniversal_rawMarker_exact_prefix
#print axioms endUniversal_rawMarker_measurable
end
end InvariantsUniversality.Chapter18
