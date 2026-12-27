import IU881Window
/-! Countable intersections at the literal Fair type. Definability
is needed for selection of the sequence, never for membership of
the individual tests in a restricted class. -/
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


variable {p : N M → Real M → Prop}

def qualifies (p : N M → Real M → Prop) (k n : N M) (c : Real M) :=
  budget M (unpack c) (S (plus k n)) ∧
    ∀ x : Real M, ¬ p n x → ∃ l, hit M (unpack c) x.v l

theorem qualifiesD (d : dataD p) (k : N M) : dataD (qualifies p k) := by
  intro Γ A i r u v
  apply D.and (budgetD (unpackV v) ((Num.const _).add u).s)
  apply allR
  apply D.imp (d u.up (RV.view (V.last _))).neg
  apply D.exN
  exact hitD (unpackV v.up.up) (RV.view (V.last _)).up.v (Num.norm (V.last _))

theorem fair_all (ad : AD M) (d : dataD p) (h : ∀ n, Fair M (p n)) :
    Fair M (fun z => ∀ n, p n z) := by
  intro k
  have ex (n) : ∃ c, qualifies p k n c := by
    obtain ⟨O,b,e⟩ := h n (S (plus k n))
    exact ⟨token M O,(coded_budget _ _).mpr b,fun z hz => by
      obtain ⟨l,t⟩ := e z hz
      exact ⟨l,(coded_hit _ _ _).mpr t⟩⟩
  obtain ⟨G,w⟩ := choose_reals ad (qualifiesD d k) ex
  let g := fun t => unpack (view M (read M G t))
  have v : V (base M) g := unpackV (RV.view ((V.const _).rd (V.root _)))
  let H := graphOn M M.omega g
  have e (n : N M) : read M H n.v = g n.v := rd_graph v n.ok
  have b : allocated H k := fun i => by rw [e]; exact (w i).1
  refine ⟨_,all_budget b,fun z hz => ?_⟩
  obtain ⟨n,t⟩ := Classical.not_forall.mp hz
  obtain ⟨l,u⟩ := (w n).2 z t
  exact ⟨l,all_hit H n (by rw [e]; exact u)⟩

theorem fair_every_row (ad : AD M) (ha : lists M I a)
    {q : M.obj → Real M → Prop}
    (d : ∀ {Γ : Type u} {A : Ctx M Γ} {f : Γ → M.obj} {x : Γ → Real M},
      V A f → RV A x → D A (fun t => q (f t) (x t)))
    (h : ∀ i, M.mem i I → Fair M (q i)) :
    Fair M fun z => ∀ i, M.mem i I → q i z := by
  let p := fun n : N M => fun z : Real M => M.mem n.v I → q n.v z
  have dp : dataD p := fun u v => (u.v.mem (V.const _)).imp (d u.v v)
  have e (n) : Fair M (p n) := by
    by_cases t : M.mem n.v I
    · exact (h _ t).mono fun _ u _ => u
    · exact (fair_true M).mono fun _ _ v => (t v).elim
  exact (fair_all ad dp e).mono fun _ u i hi => u ⟨i,index_nat ha _ hi⟩ hi

end IU881.Freeze
