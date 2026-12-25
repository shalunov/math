import IU1853Routing

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

/-- Pull the no-avoidance hypothesis through the selected levels.
Extend every old root to the preceding level, then use all immediate
ambient successors. The last coordinate reaches the next selected
level by padding each such successor within its own cone. -/
theorem Route.pull_no {ι : Type} {s : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}
    (R : Route ι s) (hs : StrictMono s) (hno : NoAvoidProduct s s P) :
    NoAvoidProduct R.a (s ∘ R.L) (fun z y => P (fun i => R.push i (z i)) y) := by
  intro d r t hr ht M Y hM hY hc hd
  obtain ⟨k,hk,hkt⟩ := ht
  cases d with
  | zero => exact (Nat.not_lt_zero k hk).elim
  | succ j =>
    let x (i : ι) := padLevel (R.a j) (r i)
    have hx (i : ι) : (x i).length = R.a j := by
      obtain ⟨m,hm,he⟩ := hr i
      exact padLevel_length (he.trans_le (R.ha.monotone (Nat.le_of_lt_succ hm)))
    have hcx : CoversAbove R.a (j+1) x M :=
      fun i w hw hp => hc i w hw ((padLevel_prefix _ _).trans hp)
    let t' := padLevel (s (R.L j)) t
    have ht' : t'.length = s (R.L j) :=
      padLevel_length (hkt.trans_le (hs.monotone (R.hL.monotone (Nat.le_of_lt_succ hk))))
    have hY' : ∀ y ∈ Y, InTree s y := by
      intro y hy
      obtain ⟨m,hm⟩ := hY y hy
      exact ⟨R.L m,hm⟩
    have hd' (u : BinNode) (hu : u.length = s (R.L j + 1)) (hp : t' <+: u) :
        ∃ y ∈ Y, u <+: y := by
      have hle : u.length ≤ s (R.L (j+1)) :=
        hu.trans_le (hs.monotone (R.hL (Nat.lt_succ_self j)))
      have htu : t <+: u := (padLevel_prefix _ _).trans hp
      obtain ⟨y,hy,huy⟩ := hd _ (padLevel_length hle) (htu.trans (padLevel_prefix _ _))
      exact ⟨y,hy,(padLevel_prefix _ _).trans huy⟩
    obtain ⟨z,y,hz,hy,hP⟩ := hno (R.L j + 1) (fun i => R.f j i (x i)) t'
      (fun i => ⟨R.L j,Nat.lt_succ_self _,R.level j i _ (hx i)⟩)
      ⟨R.L j,Nat.lt_succ_self _,ht'⟩ (fun i => R.push i '' M i) Y
      (R.push_onTree hM) hY' (R.push_coversAbove hx hM hcx) hd'
    choose w hw he using hz
    refine ⟨w,y,hw,hy,?_⟩
    change P (fun i => R.push i (w i)) y
    rwa [funext he]

#print axioms Route.pull_no

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
