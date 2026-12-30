import FirstJump.Transfer.Internal.Grid

/-! A single internal mesh for all witnesses in a bounded family. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal.Cubical
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 4100000
set_option maxRecDepth 5800
variable {x : Fn M} {U : Real M} {i j k m n b : N M}

def cert (U : Real M) (x : Fn M) (k j i n : N M) :=
  depth k i ≤ n ∧ stretch (hi i) n <
    stretch (size (fun r => stage U j n r ∧ source x k i r) n) (S (depth k i))

theorem certD (u : Inside x) (U : Real M) (k j : N M) : SeqDef M (cert U x k j) := by
  intro Γ C i n t l
  let d := t.lo.add (Num.const k)
  have h := countD (P:=fun z => slice
      (fun r => stage U j (n z) r ∧ source x k (i z) r) (n z))
    (A:=C) (by
      apply D.exR
      let r := RV.view (V.last C.up)
      let a := (Num.norm (V.last C)).up
      exact (a.eq (cylD r l.up.up)).and
        ((stageD (RV.const _) (Num.const _) l.up.up r).and (sourceD u k t.up.up r)))
  exact (d.le l).and ((stretchD t.hi l).lt (stretchD h d.s))

theorem cert_later (s : cert U x k j i m) (l : m ≤ n) : cert U x k j i n := by
  obtain ⟨d,rfl⟩ := apart l
  have a : Region M (fun r => stage U j m r ∧ source x k i r) :=
    fun t => (stageR _ _ _ t).and (windowR _ _ _ t)
  have g : Local m (fun r => stage U j m r ∧ source x k i r) :=
    fun _ _ h z => ⟨stageL _ _ _ _ _ h z.1,(windowL _ _ _).upward s.1 _ _ h z.2⟩
  refine ⟨ll s.1 (leP _ _),strict_later s.2 ?_⟩
  rw [← size_scale a g]
  exact size_mono a (Q:=fun r => stage U j (plus m d) r ∧ source x k i r)
    (fun t => (stageR _ _ _ t).and (windowR _ _ _ t)) _
    (fun _ h => ⟨stage_mono (leP _ _) _ h.1,h.2⟩)

/-- Finite choice via the model's least-number operator. This is total
even on the indices which do not contribute to the image. -/
theorem common_mesh (u : Inside x) (U : Real M) (k j b m : N M) :
    ∃ n, m ≤ n ∧ ∀ i, i < b → Above U j (source x k i) (depth k i) (hi i) →
      cert U x k j i (plus n k) := by
  let h := fun i => minim (cert U x k j i)
  have r : Inside h := graph_exists (minD (P:=fun z => cert U x k j (asN M z))
    (certD u U k j (Num.norm (V.root M)).up (Num.norm (V.last (base M)))))
  obtain ⟨w,t⟩ := finite_bound r b
  refine ⟨plus m w,leP _ _,fun i l a => cert_later (m:=h i) ?_ (ll (t i l)
    (ll (leQ _ _) (leP _ _)))⟩
  exact (min_spec (P:=cert U x k j i) (fun t => certD u U k j (Num.const i) t) a).1

theorem depth_bound (s : cert U x k j i (plus n k)) : lo i ≤ n := by
  have h := s.1
  unfold depth at h
  rw [comm (lo i),comm n] at h
  exact drop_add h

theorem cost_at (s : cert U x k j i (plus n k)) :
    widthAt n i ≤ plus
      (count (part (ticks (stage U j (plus n k)) (plus n k)) (inputAt x n i) (widthAt n i)))
      (count (part (ticks (stage U j (plus n k)) (plus n k)) (inputAt x n i) (widthAt n i))) := by
  let N := plus n k
  let Z := fun r => stage U j N r ∧ source x k i r
  let E := ticks (stage U j N) N
  have r : Region M Z := fun t => (stageR _ _ _ t).and (windowR _ _ _ t)
  have h := depth_bound s
  have t : size Z N ≤ count (part E (inputAt x n i) (widthAt n i)) := by
    apply (ticksC r N).subset (partC (ticksL (stageR _ _ _) _) _ _)
    rintro _ ⟨r,⟨u,v⟩,rfl⟩
    exact ⟨⟨r,u,rfl⟩,(source_refine h x k r).mp v⟩
  apply ll _ (sum_mono t t)
  have q : stretch (hi i) N ≤ stretch (size Z N) (S (depth k i)) := le_of_lt s.2
  have e : stretch (hi i) N = stretch (widthAt n i) (depth k i) := by
    rw [widthAt,← refine_pair (k:=k) _ h,refineAt,← stretch_assoc,comm (cut _ _),depth,cut_eq (show plus (lo i) k ≤ plus n k from s.1)]
  rw [e,stretch_s,← stretch_add] at q
  exact cancel_stretch q

def indices (U : Real M) (x : Fn M) (k j b i : N M) :=
  i < b ∧ eligible k U (source x k) valid (depth k) hi j i

theorem indicesL (u : Inside x) (U : Real M) (k j b : N M) :
    LocalPred M (indices U x k j b) :=
  fun i => (i.lt (Num.const _)).and (eligibleL (P:=valid) (sourceD u k) (ident.left.add (kon (o:=x) k)).1
    (ident (o:=x)).right.1 (fun z => (Num.const 0).lt z.hi) U j k i)

theorem width_pos (h : valid i) (n : N M) : 0 < widthAt n i := by
  have t := stretch_lt (cut n (lo i)) h
  rw [zero_stretch] at t
  exact t

end FirstJump.Transfer.Internal
