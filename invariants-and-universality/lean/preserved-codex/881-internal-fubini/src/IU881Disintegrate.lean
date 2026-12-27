import IU881Sections
/-! Jointly full arbitrary internal events have full sections at
almost every first tape. Only selection of the sequence of cover
codes uses AD. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}


def binaryD (p : Real M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x y : Γ → Real M},
    RV A x → RV A y → D A fun t => p (x t) (y t)

variable {p : Real M → Real M → Prop}

def affordable (p : Real M → Real M → Prop) (k : N M) (x : Real M) :=
  ∃ O, budget M O k ∧ ∀ y : Real M, ¬ p x y → ∃ l, hit M O y.v l

theorem affordableD (d : binaryD p) : dataD (affordable p) := by
  intro Γ A i x u v
  apply D.ex; apply D.and (budgetD (V.last _) u.up)
  apply allR; apply D.imp (d v.up.up (RV.view (V.last _))).neg
  apply D.exN
  exact hitD (V.last _).up.up (RV.view (V.last _)).up.v (Num.norm (V.last _))

theorem weaker_budget (b : budget M O n) (h : m ≤ n) : budget M O m := by
  apply D.ind (r:=fun t => m ≤ t → budget M O t → budget M O m) _ _ _ n h b
  · repeat' first | with_reducible apply budgetD | fs881
  · intro u; rw [anti u (zle _)]; exact id
  · intro t ih e v
    rcases e with e|e
    · rwa [e]
    · exact ih (ltS.mp e) (budget_sub (fun _ a => cup_mem.mpr (.inl a)) (budget_union v v))

theorem almost_budget (h : joint p) (k : N M) : Fair M (affordable p k) := by
  intro j
  obtain ⟨O,b,w⟩ := h (ev (plus k j))
  refine ⟨excess O (plus k j),weaker_budget (excess_budget b) (leQ _ _),fun x hx => ?_⟩
  apply Classical.byContradiction; intro e
  apply hx
  refine ⟨_,weaker_budget (slice_budget e) (leP _ _),fun y hy => ?_⟩
  obtain ⟨n,t⟩ := w (join x y) (by dsimp only; rw [front_join,back_join]; exact hy)
  exact ⟨n,slice_hit x y t⟩

theorem sections (ad : AD M) (d : binaryD p) (h : joint p) :
    Fair M fun x => Fair M (p x) :=
  fair_all ad (affordableD d) (almost_budget h)

theorem internal_sections (ad : AD M) (B : M.obj)
    (h : joint fun x y => M.mem (M.ordered x.v y.v) B) :
    Fair M fun x => Fair M fun y => M.mem (M.ordered x.v y.v) B :=
  sections ad (fun a b => (a.v.ord b.v).mem (V.const B)) h

theorem swap_joint (p : Real M → Real M → Prop) : joint p ↔ joint (fun y x => p x y) := by
  let sw := fun i : N M => if hi (div2 i) = 0 then S i else IU823FO.pred i
  have cin : Inside sw := by
    obtain ⟨a,e⟩ := (compDiv (bit (zeroTape M))).1.repr
    unfold sw; rw [e]; apply graph_exists; fd
  have se (i) : sw (ev i) = S (ev i) := by simp only [sw,div_even,hi_cp,ite_true]
  have so (i) : sw (S (ev i)) = ev i := by
    simp only [sw,div_odd,hi_cp,ite_eq_right nz]
    exact pred_s _
  have inv (i) : sw (sw i) = i := by
    rcases parity i with ⟨j,rfl|rfl⟩
    · rw [se,so]
    · rw [so,se]
  have inj (i j) (e : sw i = sw j) : i=j := by rw [← inv i,e,inv]
  have z (x : Real M) : selectBits sw x = join (backTape x) (frontTape x) := by
    apply Real.by_bit; intro i
    rw [select_bit cin]
    rcases parity i with ⟨j,rfl|rfl⟩
    · rw [se]
      exact (select_bit (odd_in M) x j).symm.trans (join_spec _ _ j).1.symm
    · rw [so]
      exact (select_bit (ev_in M) x j).symm.trans (join_spec _ _ j).2.symm
  have t := select_fair cin inj (fun x => p (frontTape x) (backTape x))
  simp only [z,front_join,back_join] at t
  exact t.symm

theorem reverse_sections (ad : AD M) (d : binaryD p) (h : joint p) :
    Fair M fun y => Fair M fun x => p x y :=
  sections ad (fun y x => d x y) ((swap_joint p).mp h)

end IU881.Freeze
