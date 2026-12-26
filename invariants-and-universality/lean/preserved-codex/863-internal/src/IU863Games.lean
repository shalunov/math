import IU863Pairs
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option maxRecDepth 3300

open IU823FO Classical
namespace IU863
universe u
variable {M : Model.{u}}
noncomputable section

open IU16410

/-- Internal payoff for the section d of a degree-pair test. -/
def SectionPlay (M : Model.{u}) (R d z : M.obj) :=
  ∃ a b, z = M.ordered a b ∧ Graph (val M a) a ∧ Graph (val M b) b ∧
    test M R d (join (tape (val M a)) (tape (val M b)))

theorem section_def (M : Model.{u}) (R d : M.obj) :
    D (base M) (SectionPlay M R d) := by
  unfold SectionPlay test Sets.atPair
  repeat' first | with_reducible apply RV.join | with_reducible apply V.degree |
    with_reducible apply FnV.tape | fo5

theorem section_game (M : Model.{u}) (R d : M.obj) :
    ∃ W, (∀ z, M.mem z W → ∃ p q, pairPlay (M:=M) p q z) ∧
      ∀ p q : Fn M, Inside p → Inside q →
        ((∃ z, pairPlay p q z ∧ M.mem z W) ↔ test M R d (join (tape p) (tape q))) := by
  let B := M.power (M.power (M.power M.omega))
  obtain ⟨W,v⟩ := sep (M.power (M.power B)) (section_def M R d)
  refine ⟨W,?_,?_⟩
  · intro z hz
    obtain ⟨a,b,e,u,w,_⟩ := ((v z).mp hz).2
    exact ⟨_,_,a,b,u,w,e⟩
  · rintro p q ⟨a,pa⟩ ⟨b,qb⟩
    constructor
    · rintro ⟨z,⟨i,j,pi,qj,rfl⟩,hz⟩
      obtain ⟨l,m,eq,_,_,t⟩ := ((v _).mp hz).2
      obtain ⟨rfl,rfl⟩ := op_inj (M:=M) eq
      rwa [pi.fun_eq,qj.fun_eq] at t
    · intro t
      exact ⟨_,⟨a,b,pa,qb,rfl⟩,(v _).mpr ⟨pair_bound (M:=M) (graph_bound pa)
        (graph_bound qb),a,b,rfl,by rwa [pa.fun_eq],by rwa [qb.fun_eq],
        by rwa [pa.fun_eq,qb.fun_eq]⟩⟩

def WinAt (M : Model.{u}) (R d : M.obj) (s : Fn M) (first : Prop) :=
  ∀ p q : Fn M, Inside p → Inside q →
    (∀ n, if first then p n = s (cp n (history p q n))
                 else q n = s (cp (cp n (history p q n)) (p n))) →
      (test M R d (join (tape p) (tape q)) ↔ first)

def Decision (M : Model.{u}) (R d : M.obj) (s : Fn M) :=
  Inside s ∧ (WinAt M R d s True ∨ WinAt M R d s False)

theorem decided (ad : AD M) (R d : M.obj) : ∃ s, Decision M R d s := by
  obtain ⟨W,u,v⟩ := section_game M R d
  rcases ad W u with ⟨s,h,t⟩|⟨s,h,t⟩
  · exact ⟨s,h,.inl (fun p q hp hq k => (v p q hp hq).symm.trans (t p q hp hq k))⟩
  · exact ⟨s,h,.inr (fun p q hp hq k => (v p q hp hq).symm.trans (t p q hp hq k))⟩

theorem tape_of_bit (x : Real M) : tape (bit x) = x :=
  Real.by_bit fun i => ((bitIn x).bit_tape i).trans (bit_bool _ _)

theorem tape_le {x : Real M} {p : Fn M} (h : Computes (bit x) p) : TLe (tape p) x :=
  h.bool.cong (fun i => (h.1.bit_tape i).symm)

theorem play_first {x : Real M} {s : Fn M} (hs : Computes (bit x) s) :
    ∃ p : Fn M, Computes (bit x) p ∧
      ∀ n, p n = s (cp n (history p (bit x) n)) := by
  let step := fun i t => cp t (cp (s (cp i t)) (bit x i))
  let hist := iter 0 step
  let p := fun i => s (cp i (hist i))
  have hbit := Computes.self (bitIn x)
  have ch : Computes (bit x) hist := by
    open Computes in
      exact loop (s:=fun _ => step) ident (kon _) (ident.right.right.pair
        ((hs.ap (ident.right.left.pair ident.right.right)).pair (hbit.ap ident.right.left)))
  have cp' : Computes (bit x) p := hs.ap (Computes.ident.pair ch)
  have st : Step step :=
    fun i t => t.cp (((FnV.fixed hs.1).call (i.cp t)).cp ((FnV.fixed hbit.1).call i))
  have eq := hist_calc cp'.1 hbit.1 ch.1 (iter_zero _ st) (iter_succ _ st)
  exact ⟨p,cp',fun n => by rw [eq]⟩

theorem play_second {x : Real M} {s : Fn M} (hs : Computes (bit x) s) :
    ∃ q : Fn M, Computes (bit x) q ∧
      ∀ n, q n = s (cp (cp n (history (bit x) q n)) (bit x n)) := by
  let step := fun i t => cp t (cp (bit x i) (s (cp (cp i t) (bit x i))))
  let hist := iter 0 step
  let q := fun i => s (cp (cp i (hist i)) (bit x i))
  have hbit := Computes.self (bitIn x)
  have ch : Computes (bit x) hist := by
    open Computes in
      exact loop (s:=fun _ => step) ident (kon _) (ident.right.right.pair
        ((hbit.ap ident.right.left).pair
          (hs.ap ((ident.right.left.pair ident.right.right).pair (hbit.ap ident.right.left)))))
  have cq : Computes (bit x) q := hs.ap ((Computes.ident.pair ch).pair hbit)
  have st : Step step := by
    intro Γ A i j u v
    have b := (FnV.fixed hbit.1).call u
    exact v.cp (b.cp ((FnV.fixed hs.1).call ((u.cp v).cp b)))
  have eq := hist_calc hbit.1 cq.1 ch.1 (iter_zero _ st) (iter_succ _ st)
  exact ⟨q,cq,fun n => by rw [eq]⟩

theorem decision_value {R d : M.obj} {s : Fn M} (u : Decision M R d s)
    (x : Real M) (hx : TLe (code s) x) :
    test M R d x ↔ WinAt M R d s True := by
  have hs := codeRead u.1 hx
  constructor
  · intro h
    apply u.2.resolve_right
    intro k
    obtain ⟨q,hq,w⟩ := play_second hs
    have t := k (bit x) q (bitIn _) hq.1 (by simpa only [ite_false] using w)
    rw [tape_of_bit] at t
    have e := (degree_eq (join x (tape q)) x).mpr
      ⟨join_le (TLe.refl _) (tape_le hq),join_l _ _⟩
    unfold test at t
    rw [e] at t
    exact t.mp h
  · intro k
    obtain ⟨p,hp,w⟩ := play_first hs
    have t := k p (bit x) hp.1 (bitIn _) (by simpa only [ite_true] using w)
    rw [tape_of_bit] at t
    have e := (degree_eq (join (tape p) x) x).mpr
      ⟨join_le (tape_le hp) (TLe.refl _),join_r _ _⟩
    unfold test at t
    rw [e] at t
    exact t.mpr trivial

theorem eval_decision {R : M.obj} {r c : Real M} {s : Fn M}
    (u : Decision M R (degree r) s) (h : TLe (code s) (join c r)) :
    EvalAt M R c r := by
  intro y hy
  rw [decision_value u y (h.trans hy)]
  constructor
  · exact fun w => ⟨code s,fun x hx => (decision_value u x hx).mpr w⟩
  · rintro ⟨a,ha⟩
    exact (decision_value u (join a (code s)) (join_r _ _)).mp
      (ha _ (join_l _ _))

/-- The base may depend on r in this theorem. -/
theorem pointwise (ad : AD M) (R : M.obj) (r : Real M) :
    ∃ c, EvalAt M R c r := by
  obtain ⟨s,h⟩ := decided ad R (degree r)
  exact ⟨code s,eval_decision h (join_l _ _)⟩

def Readable (M : Model.{u}) (R : M.obj) :=
  ∃ c : Real M, AE (fun r => ∃ s, Decision M R (degree r) s ∧ TLe (code s) (join c r))

theorem stable_of_readable {R : M.obj} (u : Readable M R) : Stable M R := by
  obtain ⟨c,h⟩ := u
  refine ⟨c,h.mono ?_⟩
  rintro r ⟨s,k,w⟩
  exact eval_decision k w

end
end IU863
