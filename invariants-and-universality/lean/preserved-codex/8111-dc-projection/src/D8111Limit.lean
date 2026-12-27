import D8111Closed

/-! The certificate relation is closed for the product of the actual
play topology and the internal Baire space. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

variable {p q : Plays M} {f g : Fn M} {n m : N M} {r : Real M}
theorem real_prefix (u : Inside f) (v : Inside g) (t : Prefix f g n) :
    Agree (realOf f) (realOf g) n := by
  intro i e
  rw [realOf,realOf,(left_in u).bit_tape,(left_in v).bit_tape,leftSeq,leftSeq,t _ e]

def Approaches (r : Real M) (p : Plays M) (f : Fn M) :=
  ∀ n, ∃ q : Plays M, ∃ g : Fn M, Inside g ∧ ClosedSet r q g ∧
    (plays M).near p q n ∧ Prefix f g n

def depth (l : N M) := lo (pred (hi l))
theorem cylinder_congr (B : Basis C) {v w : C.X} (k : N M)
    (e : C.near v w (lo (pred k))) :
    CylTest B (C.addr v) k ↔ CylTest B (C.addr w) k := by
  rw [CylTest,CylTest,(B.near v w _).mp e]
theorem reason_congr (l w i : N M)
    (e : (plays M).near p q (depth l)) (a : Agree (realOf f) (realOf g) (depth l))
    (t : f (child w i) = g (child w i)) (s : f (child w 0) = g (child w 0)) :
    reason (tripleBasis M) (tripleAddr p f) l w (pos (rightSeq f)) i ↔
      reason (tripleBasis M) (tripleAddr q g) l w (pos (rightSeq g)) i := by
  have z : CylTest (tripleBasis M) (tripleAddr p f) (hi l) ↔
      CylTest (tripleBasis M) (tripleAddr q g) (hi l) :=
    cylinder_congr (tripleBasis M) (v:=(p,realOf f)) (w:=(q,realOf g)) _ ⟨e,a⟩
  simp only [reason,pos,rightSeq,t,s,z]

theorem get_reason (u : Inside f) (h : Approaches r p f) (w i : N M) :
    ∃ q : Plays M, ∃ g : Fn M, ClosedSet r q g ∧ rightSeq f w = rightSeq g w ∧
      (reason (tripleBasis M) (tripleAddr p f) (tag r w) w (pos (rightSeq f)) i ↔
       reason (tripleBasis M) (tripleAddr q g) (tag r w) w (pos (rightSeq g)) i) := by
  let l := depth (tag r w)
  let b := cp w (cp (child w i) (child w 0))
  obtain ⟨q,g,v,c,a,d⟩ := h (S (cp l b))
  have dl : l ≤ S (cp l b) := ll (cpL _ _) (le_of_lt (next _))
  have eb : b < S (cp l b) := ltS.mpr (cpR _ _)
  have ee : (plays M).near p q l :=
    ⟨fun j x => a.1 j (tll x dl),fun j x => a.2 j (tll x dl)⟩
  refine ⟨q,g,c,congrArg hi (d w (llt (cpL _ _) eb)),?_⟩
  exact reason_congr _ _ _ ee ((real_prefix u v d).mono dl)
    (d _ (llt (ll (cpL _ _) (cpR _ _)) eb)) (d _ (llt (ll (cpR _ _) (cpR _ _)) eb))

theorem is_closed (u : Inside f) (h : Approaches r p f) : ClosedSet r p f := by
  refine ⟨fun i => ?_,?_,fun w => ?_⟩
  · obtain ⟨q,g,v,c,_,d⟩ := h (S i)
    have e := c.1 i
    rwa [← (real_prefix u v d i (next _)),← d i (next _)] at e
  · obtain ⟨_,_,c,e,_⟩ := get_reason u h (nilW M) 0
    exact fun a => c.2.1 (e.symm.trans a)
  constructor
  · intro e i
    obtain ⟨_,_,c,d,b⟩ := get_reason u h w i
    exact fun a => (c.2.2 w).1 (d.symm.trans e) i (b.mp a)
  intro j
  constructor
  · obtain ⟨_,_,c,d,b⟩ := get_reason u h w (pred (rightSeq f w))
    apply b.mpr
    rw [d]
    exact ((c.2.2 w).2 (fun z => j (d.trans z))).1
  intro i t
  obtain ⟨_,_,c,d,b⟩ := get_reason u h w i
  rw [d] at t
  exact fun a => ((c.2.2 w).2 (fun z => j (d.trans z))).2 i t (b.mp a)

end IU8111DC
