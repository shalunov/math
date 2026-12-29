import RR.ModelRadiusRows
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart OpenMass Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} {i : Γ → N M}
variable {p q : Op M} {R B t r L : Real M} {n j k : N M}

def Ready (p : Op M) (R r : Real M) (n : N M) :=
  ∃ k, Hits p (data R r) (cp n k)

theorem readyD (p : Op M) (R : Real M) (v : RV A x) (u : Num A i) :
    D A (fun z => Ready p R (x z) (i z)) :=
  D.exN (hitsD p (dataD R v.up) (u.up.cp (Num.norm (V.last A))))

/-- At ties use one fixed good input. A finite grid can consist entirely
of exceptional inputs, so defaulting to the integer zero would spoil the bound. -/
def safe (p : Op M) (R t r : Real M) (n : N M) :=
  if Ready p R r n then indexAt p R r n else indexAt p R t n

theorem safeD (p : Op M) (R t : Real M) (v : RV A x) (u : Num A i) :
    Num A (fun z => safe p R t (x z) (i z)) :=
  Num.cond (readyD p R v u) (indexD p R v u) (indexD p R (RV.const t) u)

theorem safe_hits (c : Consistent p R) (h : Hits p (data R r) (cp n k)) :
    safe p R t r n = k := by
  have a : Ready p R r n := ⟨_,h⟩
  rw [safe,ite_eq_left a]
  exact c _ _ _ _ (min_spec (P:=fun i => Hits p (data R r) (cp n i))
    (fun i => hitsD p (RV.const _) ((Num.const _).cp i)) a).1 h

theorem safe_good (a : Single p R r) (t : Real M) (n : N M) :
    safe p R t r n = indexAt p R r n := by
  obtain ⟨k,b,_⟩ := a n
  exact ite_eq_left (show Ready p R r n from ⟨k,b⟩)

/-- Positive evidence at any tape persists at a good extension.
Consequently the fallback preserves arbitrary pointwise guarantees. -/
theorem safe_all (d : Small L) (s : ∀ x, ¬AllOpen L x → Single p R x)
    (e : ¬AllOpen L t) {P : N M → Prop}
    (v : ∀ x, ¬AllOpen L x → P (indexAt p R x n)) (r : Real M) :
    P (safe p R t r n) := by
  by_cases y : Ready p R r n
  · obtain ⟨k,b⟩ := y
    obtain ⟨u,l⟩ := hits_open R p _ _ b
    obtain ⟨x,g,f⟩ := meet_good d r u
    rw [safe_hits (consistency d s) b,← (index_spec (s _ f) _ _).mp (l x g)]
    exact v x f
  rw [safe,ite_eq_right y]
  exact v t e

def clean (p : Op M) (R t r : Real M) :=
  tape (fun n => bit r (cp (S n) (safe p R t r n)))

theorem cleanD (p : Op M) (R t : Real M) (v : RV A x) :
    RV A (fun z => clean p R t (x z)) := by
  apply FnV.tape
  let n := Num.norm (V.last A)
  exact bitD v.up (n.s.cp (safeD p R t v.up n))

theorem clean_bit (p : Op M) (R t r : Real M) (n : N M) :
    bit (clean p R t r) n = bit r (cp (S n) (safe p R t r n)) := by
  let i := Num.norm (V.root M)
  have d : Inside (fun j => bit r (cp (S j) (safe p R t r j))) :=
    graph_exists (bitD (RV.const r) (i.s.cp (safeD p R t (RV.const r) i)))
  rw [clean,d.bit_tape,bit_bool]

theorem clean_good (a : Single p R r) (t : Real M) :
    clean p R t r = selected p R r := by
  apply Real.by_bit
  intro i
  rw [clean_bit,selected_bit,safe_good a]

theorem safe_focus (p : Op M) (R t r : Real M) (n : N M) :
    safe (focus p) R t r n = safe p R (column t 0) (column r 0) n := by
  simp only [safe,Ready,focus_hits,focus_index]
  congr 1

theorem clean_splice (p : Op M) (R t r w : Real M) (n : N M) :
    let x := splice r w (S n)
    safe (focus p) R t x n = safe (focus p) R t r n ∧
      Agree (clean (focus p) R t x) (clean (focus p) R t r) n ∧
      bit (clean (focus p) R t x) n = bit w (safe (focus p) R t r n) := by
  have z := splice_other r w (Ne.symm (sn n))
  have u (j) : safe (focus p) R t (splice r w (S n)) j = safe (focus p) R t r j := by
    rw [safe_focus,z,← safe_focus]
  refine ⟨u n,fun j l => ?_,?_⟩
  · rw [clean_bit,clean_bit,u,splice_bit,lo_cp,ite_eq_right (ne_of_lt (ss.mpr l))]
  rw [clean_bit,u,splice_bit,lo_cp,hi_cp,ite_eq_left rfl]

theorem clean_timed (c : Consistent p R) (h : Timed B R q p k n r) (t : Real M) :
    stage (readings (pull q) B r) k n (clean p R t r) := by
  obtain ⟨v,l,u,y⟩ := h
  refine ⟨v,l,bit_one.mp ((listed _ _ _).mpr u),(queries_spec _ _).mp ?_⟩
  intro i e
  obtain ⟨w,b⟩ := (listed _ _ _).mp (y i e)
  obtain ⟨a,g⟩ := (column_rule _ _ _ _ _).mp b
  rw [graph_spec,clean_bit,safe_hits c ⟨_,a⟩,g]

end RR.Internal.Rounding
