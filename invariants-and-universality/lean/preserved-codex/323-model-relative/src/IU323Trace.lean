import IU323Codes
open IU16410 IU823FO Classical
noncomputable section
namespace IU323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : M.obj} {f g : Γ → M.obj}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

theorem countΩ (M : Model.{u}) : Count M M.omega :=
  counted (V.root M) fun x hx => ⟨⟨x,hx⟩,rfl⟩

def pad (M : Model.{u}) (a : M.obj) :=
  un M (pushSet M (0 : N M).v a) (pushSet M (1 : N M).v M.omega)
theorem vpad (h : V A f) : V A (fun x => pad M (f x)) :=
  ((vpush (V.const _) h).pair (V.const _)).su

theorem Small.un (ha : Small M a) (hb : Small M b) : Small M (IU323.un M a b) :=
  ⟨fun _ hz => memUn.mp hz |>.elim (ha.1 _) (hb.1 _),ha.2.un hb.2⟩

theorem padX (h : Count M a) : M.mem (pad M a) (X M) := by
  apply memX.mpr
  have k : Large M M.omega := ⟨⟨fun z hz => numC ⟨z,hz⟩,countΩ _⟩,
    infiniteOf (V.root M) N.ok (fun _ _ e => N.ext e)⟩
  have w := pushLarge (numC 1) k
  refine ⟨(pushed _ h).un w.1,?_⟩
  rintro ⟨n,s,hs⟩
  exact w.2 ⟨n,s,fun z hz => hs z (memUn.mpr (.inr hz))⟩

theorem pad_inj (ha : Small M a) (hb : Small M b) (e : pad M a = pad M b) : a = b := by
  have inc {p q : M.obj} (hp : Small M p) (hq : Small M q)
      (u : pad M p = pad M q) : M.sub p q := by
    intro x hx
    have k : M.mem (zip M (0 : N M).v x) (pad M p) :=
      memUn.mpr (.inl ((memPush _).mpr ⟨_,hx,rfl⟩))
    rw [u] at k
    rcases memUn.mp k with k|k
    · obtain ⟨y,hy,w⟩ := (memPush _).mp k
      exact (zip_inj (numC _) (hp.1 _ hx) (numC _) (hq.1 _ hy) w).2.symm ▸ hy
    · obtain ⟨y,hy,w⟩ := (memPush _).mp k
      exact (nz (N.ext (zip_inj (numC _) (hp.1 _ hx) (numC _) (numC ⟨y,hy⟩) w).1.symm)).elim
  exact M.ext _ _ fun x => ⟨inc ha hb e x,inc hb ha e.symm x⟩

def pattern (M : Model.{u}) (s a : M.obj) :=
  cut M M.omega (fun z => M.mem (read M s z) a)

theorem vpattern (s : M.obj) (h : V A f) : V A (fun x => pattern M s (f x)) := by
  unfold pattern; apply vcut (V.const _); fo

theorem patternC (s a : M.obj) : M.mem (pattern M s a) (C M) := by
  apply (M.power_spec _ _).mpr
  intro x hx
  rw [pattern,cut_spec _ (by fo)] at hx
  exact hx.1

theorem pattern_inj {s : M.obj} (hs : ∀ x, M.mem x c → ∃ i : N M, read M s i.v = x)
    (ha : M.sub a c) (hb : M.sub b c) (e : pattern M s a = pattern M s b) : a = b := by
  apply M.ext
  intro x
  by_cases hx : M.mem x c
  · obtain ⟨i,rfl⟩ := hs x hx
    have u (p : M.obj) : M.mem i.v (pattern M s p) ↔ M.mem (read M s i.v) p := by
      rw [pattern,cut_spec _ (by fo),and_iff_right i.ok]
    rw [← u,e,u]
  · exact ⟨fun h => (hx (ha x h)).elim,fun h => (hx (hb x h)).elim⟩

def rect (M : Model.{u}) (a b : M.obj) := cut M (C M) fun z =>
  ∃ x y, M.mem x a ∧ M.mem y b ∧ zip M x y = z
theorem vrect (u : V A f) (v : V A g) : V A (fun x => rect M (f x) (g x)) := by
  unfold rect; apply vcut (V.const _)
  repeat' first | with_reducible apply vzip | fo1

theorem memRect : M.mem c (rect M a b) ↔ ∃ x y, M.mem x a ∧ M.mem y b ∧ zip M x y = c := by
  rw [rect,cut_spec _ (by repeat' first | with_reducible apply vzip | fo1)]
  exact ⟨And.right,fun e => ⟨by obtain ⟨x,y,_,_,rfl⟩ := e; exact zipC _ _,e⟩⟩

theorem rectSmall (ha : Count M a) (hb : Count M b) : Small M (rect M a b) :=
  ⟨fun _ h => by obtain ⟨x,y,_,_,rfl⟩ := memRect.mp h; exact zipC _ _,
    countPair (F:=zip M) vzip ha hb (fun _ => memRect.mp)⟩

def pairSm (M : Model.{u}) (i j : N M) := M.pair i.v j.v
theorem pairSmall (i j : N M) : Small M (pairSm M i j) := by
  constructor
  · intro z hz
    rcases (M.pair_spec _ _ _).mp hz with rfl|rfl
    · exact numC _
    · exact numC _
  · apply Count.sub (countΩ _)
    intro z hz
    rcases (M.pair_spec _ _ _).mp hz with rfl|rfl
    · exact i.ok
    · exact j.ok

/-- All tests of depth n with points in U, including both choices of sign. -/
def tests (M : Model.{u}) (U : M.obj) : Nat → M.obj
  | 0 => pairSm M 0 0
  | n+1 => rect M U (rect M (pairSm M 0 1) (tests M U n))
theorem vtests (n : Nat) (u : V A f) : V A (fun x => tests M (f x) n) := by
  induction n with
  | zero => exact V.const _
  | succ n ih => exact vrect u (vrect (V.const _) ih)
theorem testSmall (n : Nat) (u : Count M a) : Small M (tests M a n) := by
  induction n with
  | zero => exact pairSmall _ _
  | succ n ih => exact rectSmall u (rectSmall (pairSmall 0 1).2 ih.2).2

def sign (M : Model.{u}) (p x : M.obj) : N M := if M.mem x p then 1 else 0
def fits (M : Model.{u}) (p : M.obj) : Nat → M.obj → Prop
  | 0,z => z = (0 : N M).v
  | n+1,z => ∃ x w, M.mem x (C M) ∧ M.mem w (C M) ∧ fits M p n w ∧
      zip M x (zip M (sign M p x).v w) = z

theorem dfits (n : Nat) (u : V A f) (v : V A g) :
    D A (fun x => fits M (f x) n (g x)) := by
  induction n generalizing Γ with
  | zero => exact v.eq (V.const _)
  | succ n ih =>
    simp only [fits]
    apply D.ex; apply D.ex
    apply D.and (by fo); apply D.and (by fo)
    apply D.and (ih u.up.up (V.last _))
    apply V.eq _ v.up.up
    apply vzip (V.last A).up
    apply vzip _ (V.last _)
    apply Num.v
    unfold sign
    apply Num.cond <;> fo

def traces (M : Model.{u}) (n : Nat) (U F : M.obj) :=
  cut M (tests M U n) (fun z => ∃ p, M.mem p F ∧ fits M p n z)
theorem vtraces (n : Nat) (u : V A f) (v : V A g) :
    V A (fun x => traces M n (f x) (g x)) := by
  unfold traces
  apply vcut (vtests n u)
  apply D.ex; apply D.and ((V.last _).mem v.up.up)
  exact dfits _ (V.last _) (V.last _).up
theorem memTraces (n : Nat) : M.mem c (traces M n a b) ↔
    M.mem c (tests M a n) ∧ ∃ p, M.mem p b ∧ fits M p n c := by
  apply cut_spec
  apply D.ex; apply D.and (by fo)
  exact dfits _ (V.last _) (V.root _).up

theorem traceSmall (n : Nat) (u : Count M a) : Small M (traces M n a b) := by
  have h : M.sub (traces M n a b) (tests M a n) := fun _ hc => ((memTraces n).mp hc).1
  exact ⟨fun x hx => (testSmall n u).1 _ (h _ hx),(testSmall n u).2.sub h⟩

end IU323
