import CETape
open IU16410 IU823FO Classical
noncomputable section
namespace CE321.Bridge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

variable {U : M.obj} {p q : M.obj → Prop}
def Test (M : Model.{u}) (U : M.obj) (p : M.obj → Prop) :=
  ∃ a, M.mem a U ∧ ∀ x, M.mem x a ↔ Tape M x ∧ p x

theorem Test.congr (h : Test M U p) (e : ∀ x, Tape M x → (p x ↔ q x)) : Test M U q := by
  obtain ⟨a,t,b⟩ := h
  exact ⟨a,t,fun x => (b x).trans (and_congr_right (e x))⟩

theorem Test.neg (h : Test M U p) (s : Sigma M U) : Test M U (fun x => ¬ p x) := by
  obtain ⟨a,t,b⟩ := h
  obtain ⟨c,k,l⟩ := s.2.2.1 _ t
  refine ⟨c,k,fun x => (l x).trans (and_congr_right fun hx => ?_)⟩
  rw [b,and_iff_right hx]

theorem noTest (s : Sigma M U) : Test M U (fun _ => False) :=
  ⟨_,s.2.1,fun _ => iff_of_false (M.empty_spec _) And.right⟩

theorem guardTest (s : Sigma M U) (a : Prop) (h : a → Test M U p) :
    Test M U (fun x => a ∧ p x) := by
  by_cases e : a
  · exact (h e).congr fun _ _ => (and_iff_right e).symm
  exact (noTest s).congr fun _ _ => iff_of_false id (fun h => e h.1)

theorem exTest (s : Sigma M U) {r : N M → M.obj → Prop}
    (d : D (base M).up (fun t => r (asN M t.1) t.2))
    (h : ∀ i, Test M U (r i)) : Test M U (fun x => ∃ i, r i x) := by
  let F := fun z => cut M (tapes M) (r (asN M z))
  have v : V (base M) F := dcut (V.const _) d
  let G := graph M M.omega F
  have eq (i : N M) (x) : M.mem x (read M G i.v) ↔ Tape M x ∧ r i x := by
    unfold G; rw [read_graph v i.ok]; unfold F; rw [asN_v]
    have w : D (base M) (r i) := by
      have t : D (base M) (fun x => r (asN M i.v) x) := by
        apply D.pull (r:=fun x => (i.v,x)) d
        intro g hg
        rcases hg with rfl|⟨g,hg,rfl⟩
        · exact .inl rfl
        rcases hg with rfl|⟨b,rfl⟩ <;> exact Ctx.param _ _
      rwa [asN_v] at t
    rw [mem_cut _ w,mem_tapes]
  have u (i : N M) : M.mem (read M G i.v) U := by
    obtain ⟨a,k,b⟩ := h i
    rwa [M.ext _ a fun x => (eq i x).trans (b x).symm]
  obtain ⟨a,k,b⟩ := s.2.2.2.1 _ u
  refine ⟨a,k,fun x => (b x).trans ?_⟩
  simp only [eq,exists_and_left]

theorem allTest (s : Sigma M U) {r : N M → M.obj → Prop}
    (d : D (base M).up (fun t => r (asN M t.1) t.2))
    (h : ∀ i, Test M U (r i)) : Test M U (fun x => ∀ i, r i x) := by
  have e := exTest s (r:=fun i x => ¬ r i x) d.neg (fun i => (h i).neg s)
  exact (e.neg s).congr fun _ _ => by simp

theorem digitTest (s : Sigma M U) (i j : N M) :
    Test M U (fun x => IU311Internal.Digit M x i j) := by
  rcases casesN j with rfl|⟨k,rfl⟩
  · have h : Test M U (basic M i none) := s.2.2.2.2 i none
    exact (h.neg s).congr fun _ _ => ⟨fun e => ⟨e,.inl rfl⟩,And.left⟩
  have h : Test M U (basic M i (some k)) := s.2.2.2.2 i (some k)
  apply h.congr
  intro x hx
  rcases (hx.2 i) with a|a
  · rw [IU311Internal.digit_bit x i k ((M.power_spec _ _).mpr a)]
    exact and_iff_right a
  exact iff_of_false (fun h => real_blank M (show M.sub (blank M) M.omega from a ▸ h.1))
    (fun h => h.1 a)

def matchWord (M : Model.{u}) (w : N M) (x : M.obj) :=
  ∀ i : N M, i < lo w → (IU311Internal.Digit M x (lo i) (hi i) ↔ look w i = 1)
theorem wordTest (s : Sigma M U) (w : N M) : Test M U (matchWord M w) := by
  unfold matchWord
  apply allTest s
  · unfold IU311Internal.Digit; fw
  intro i
  by_cases e : i < lo w
  · have d := digitTest s (lo i) (hi i)
    by_cases t : look w i = 1
    · exact d.congr fun _ _ => by simp [e,t]
    exact (d.neg s).congr fun _ _ => by simp [e,t]
  exact ((noTest s).neg s).congr fun _ _ => by simp [e]

theorem word_match (p : M.obj) (n : N M) :
    ∃ w, matchWord M w p ∧ ∀ q, matchWord M w q → IU311Internal.Prefix M n p q := by
  let a : Real M := ⟨_,(M.power_spec _ _).mp (IU311Internal.padReal_valid (M:=M) p)⟩
  let w := tab (cp n n) (bit a)
  have lw : lo w = cp n n := lo_cp _ _
  have hp : matchWord M w p := by
    intro i hi
    rw [lw] at hi
    unfold w
    rw [look_tab (bitIn _) hi]
    change _ ↔ (if M.mem i.v (IU311Internal.padReal M p) then (1 : N M) else 0) = 1
    have t : M.mem i.v (IU311Internal.padReal M p) ↔ IU311Internal.Digit M p (lo i) (IU823FO.hi i) := by
      unfold IU311Internal.padReal IU311Internal.Digit
      rw [IU311Internal.mem_cut _ (by fw),and_iff_right i.ok,asN_v]
    rw [t]; split
    · exact iff_of_true (by assumption) rfl
    exact iff_of_false (by assumption) (Ne.symm (sn 0))
  refine ⟨w,hp,?_⟩
  intro q hq i j e t
  have b : cp i j < lo w := by rw [lw]; exact cp_lt (llt (monoL _ (.inr e)) (strictR _ t))
  have a := (hp _ b).trans (hq _ b).symm
  rwa [lo_cp,hi_cp] at a

theorem openTest (s : Sigma M U) (h : IU311Internal.OpenPads M a) : Test M U (fun x => M.mem x a) := by
  let P := fun w => ∀ y, Tape M y → matchWord M w y → M.mem y a
  have e : Test M U (fun x => ∃ w, P w ∧ matchWord M w x) := by
    apply exTest s
    · unfold P Tape matchWord IU311Internal.Digit; repeat' first | pstep | fo6
    intro w; exact guardTest s _ (fun _ => wordTest s w)
  apply e.congr
  intro x hx
  constructor
  · rintro ⟨w,u,k⟩; exact u _ hx k
  intro ha
  obtain ⟨n,v⟩ := h.2 x ha
  obtain ⟨w,b,c⟩ := word_match x n
  exact ⟨w,fun y p q => v y ((pad _).mpr p) (c _ q),b⟩

end CE321.Bridge
