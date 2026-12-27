import J223Plan
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Path
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
namespace Plan
variable (P : Plan M)

def live (K : M.obj) (n : N M) (v : M.obj) :=
  Positive M M.omega (fun z => M.mem (splice M M.omega (P.mask n) v z) K)

def avail (K j v d : M.obj) :=
  ∃ z, M.mem z K ∧ Same M (P.mask (P.tag j)) z v ∧
    P.live K (S (P.tag j)) z ∧ P.out j z = d

def regular (K : M.obj) := ∀ z, M.mem z K → ∀ j, M.mem j P.J → P.clean j z

theorem liveD {v : Γ → M.obj} {n : Γ → N M} (K : M.obj)
    (a : Num A n) (b : V A v) :
    D A (fun x => P.live K (n x) (v x)) := by
  unfold live Positive
  repeat' first | with_reducible apply P.maskD | cp223step

theorem eqReal {f g : Γ → Real M} (h : RV A f) (k : RV A g) :
    D A (fun x => f x = g x) :=
  (h.v.eq k.v).congr fun _ => ⟨Real.ext,congrArg Real.v⟩

theorem availD {j v d : Γ → M.obj} (K : M.obj) (a : V A j) (b : V A v) (c : V A d) :
    D A (fun x => P.avail K (j x) (v x) (d x)) := by
  unfold avail Same out Output row tag slot
  repeat' first | with_reducible apply eqReal | with_reducible apply P.liveD | with_reducible apply P.maskD | cp223step

theorem live_eq (h : Same M (P.mask n) v t) : P.live K n v ↔ P.live K n t := by
  unfold live
  simp only [splice_eq h]

theorem live_witness (h : P.live K n v) :
    ∃ z, M.mem z K ∧ Same M (P.mask n) z v := by
  obtain ⟨t,_,q⟩ := pos_exists h
  exact ⟨_,q,filled (P.mask_sub _) _ _⟩

theorem live_start (sec : Sections M) (h : Positive M M.omega (fun t => M.mem t K)) :
    ∃ v, P.live K 0 v := by
  have e := next_pos sec (P.mask_sub 0) (fun t => M.mem t K)
    (by unfold Positive; cp223) (by intro r; cp223)
  obtain ⟨v,_,u,a⟩ := pos_exists (pos_inter h e)
  exact ⟨v,a u⟩

theorem live_step (sec : Sections M) (h : P.live K n v) :
    Positive M M.omega (fun r =>
      M.mem (splice M M.omega (P.mask n) v r) K ∧
      P.live K (S n) (splice M M.omega (P.mask n) v r)) := by
  let G := fun r => M.mem (splice M M.omega (P.mask n) v r) K
  have e := next_pos sec (P.mask_sub (S n)) G
    (by unfold G Positive; cp223) (by intro r; unfold G; cp223)
  apply posImp (pos_inter h e)
  intro r _ u
  refine ⟨u.1,?_⟩
  apply posImp (u.2 u.1)
  intro t _ g
  have eq : splice M M.omega (P.mask (S n)) (splice M M.omega (P.mask n) v r) t =
      splice M M.omega (P.mask n) v (splice M M.omega (P.mask (S n)) r t) := by
    apply rows_eq (spliced _ _ _ _ _) (spliced _ _ _ _ _)
    intro i hi
    by_cases k : M.mem i (P.mask n)
    · rw [splice_at hi,splice_at hi,ite_eq_left k,
        ite_eq_left (P.mono (le_of_lt (next n)) _ k),splice_at hi,ite_eq_left k]
    rw [splice_at hi,splice_at hi,ite_eq_right k,splice_at hi]
    split
    next => rw [splice_at hi,ite_eq_right k]
    next => rfl
  rw [eq]
  exact g

/-- The projection of the live continuations has positive original
marginal. Zero-one and marginal equality transfer it to every raw lift. -/
theorem avail_ae (sec : Sections M) (zero : ZeroOne M)
    (u : P.regular K) (hj : M.mem j P.J) (h : P.live K (P.tag j) v) :
    Typical M P.L (fun t => P.avail K j v (Raw M (read M P.R j) t)) := by
  let Q := fun r => P.avail K j v (Output M P.I P.a (read M P.H j) r)
  apply (marginal (P.family _ hj) (P.lift _ hj) (P.avail K j v)
    (P.availD K (V.const _) (V.const _) (V.root _))).mp
  have g : Typical M P.I Q ∨ Null M P.I Q := by
    apply zero ⟨P.p,P.hp⟩ Q
    · apply P.availD <;> (try unfold Output) <;> cp223
    intro r t _ _ e
    unfold Q Output
    rw [flip_draw e]
  refine g.resolve_right ?_
  intro bad
  have k : Typical M P.I (fun t => ¬ Q t) := bad.subset fun _ _ v => byContradiction v
  have a := pos_inter (P.live_step sec h) (typical_pair (P.clean_ae sec hj)
    (pull (into_copy P.hp (P.tag j)) k))
  obtain ⟨r,_,⟨hr,ar⟩,b,c⟩ := pos_exists a
  apply c
  refine ⟨_,hr,filled (P.mask_sub _) _ _,ar,P.out_eq (u _ hr j hj) b ?_⟩
  intro i hi
  rw [splice_at (show M.mem (P.pos j i) M.omega from N.ok _),ite_eq_right (P.future hj hi)]

end Plan
end IU223FO.Path
