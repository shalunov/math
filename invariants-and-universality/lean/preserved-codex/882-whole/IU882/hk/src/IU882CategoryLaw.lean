import IU882CategoryGame
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Baire
open Ray
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {p q f : Fn M} {x y z : Real M} {r t : Γ → Real M}


def Testable (P : Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M}, RV A x → D A (fun a => P (x a))

variable {P : Real M → Prop}
theorem category_game (d : Testable P) :
    ∃ W, (∀ z, M.mem z W → ∃ p q, pairPlay (M:=M) p q z) ∧
    ∀ p q : Fn M, Inside p → Inside q →
      ((∃ z, pairPlay p q z ∧ M.mem z W) ↔ P (display p q)) := by
  let B := M.power (M.power (M.power M.omega))
  let H := fun z => ∃ f g, z = M.ordered f g ∧ Graph (val M f) f ∧
    Graph (val M g) g ∧ P (display (val M f) (val M g))
  have hd : D (base M) H := by
    unfold H
    repeat' first | with_reducible apply d | with_reducible apply dDisplay | fo882
    exact d (dDisplay (FnV.rd (V.last _).up) (FnV.rd (V.last _)))
  obtain ⟨W,e⟩ := sep (M.power (M.power B)) hd
  refine ⟨W,fun z hz => ?_,fun p q hp hq => ⟨?_,?_⟩⟩
  · obtain ⟨f,g,eq,u,v,_⟩ := ((e _).mp hz).2
    exact ⟨_,_,f,g,u,v,eq⟩
  · rintro ⟨z,⟨u,v,a,b,rfl⟩,hz⟩
    obtain ⟨f,g,eq,_,_,l⟩ := ((e _).mp hz).2
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) eq
    rwa [a.fun_eq,b.fun_eq] at l
  · intro k
    obtain ⟨f,a⟩ := hp
    obtain ⟨g,b⟩ := hq
    refine ⟨_,⟨_,_,a,b,rfl⟩,(e _).mpr ⟨?_,f,g,rfl,by rwa [a.fun_eq],
      by rwa [b.fun_eq],by rwa [a.fun_eq,b.fun_eq]⟩⟩
    have u : M.mem f B := graph_bound a
    have v : M.mem g B := graph_bound b
    apply (M.power_spec _ _).mpr
    intro x hx
    rcases (M.pair_spec _ _ _).mp hx with rfl|rfl <;>
      apply (M.power_spec _ _).mpr <;> intro y hy <;>
      rcases (M.pair_spec _ _ _).mp hy with rfl|rfl <;> assumption




theorem dichotomy (ad : AD M) (d : Testable P) (e : ∀ x y, E0 x y → (P x ↔ P y)) :
    Comeager M P ∨ Comeager M (fun x => ¬ P x) := by
  obtain ⟨W,h,k⟩ := category_game d
  rcases ad W h with ⟨s,g,t⟩|⟨s,g,t⟩
  · left; apply large_mono (generic_large True g)
    intro x a
    obtain ⟨p,q,u,v,b,c⟩ := realize_generic g a
    exact (e _ _ c).mpr ((k p q u v).mp ((t p q u v b).mpr trivial))
  · right; apply large_mono (generic_large False g)
    intro x a r
    obtain ⟨p,q,u,v,b,c⟩ := realize_generic g a
    exact (t p q u v b).mp ((k p q u v).mpr ((e _ _ c).mp r))

def usual (M : Model.{u}) (G : M.obj) := Comeager M (fun z => M.mem (cls z) G)

theorem dUsual (M : Model.{u}) : D (base M) (usual M) := by
  unfold usual Comeager
  change D (base M) (fun G => ∃ O : Real M, Dense (hits O) ∧
    ∀ x, (∀ n, hits O n x) → M.mem (cls x) G)
  unfold Dense hits
  repeat' first | with_reducible apply D.allR | with_reducible apply dAgree | with_reducible apply dCylinder | fo882

theorem categoryLaw (ad : AD M) : ∃ K, CategoryQ M K := by
  have pair (A) : usual M A ∨ usual M (diff M (Q M) A) := by
    have t : Testable (fun x : Real M => M.mem (cls x) A) :=
      fun h => (vCls h).mem (V.const _)
    rcases dichotomy (P:=fun x => M.mem (cls x) A) ad t (fun x y h => by rw [(cls_eq x y).mpr h]) with a|a
    · exact .inl a
    exact .inr (large_mono a fun x b => (diff_spec _ _ _).mpr ⟨(q_spec _).mpr ⟨_,rfl⟩,b⟩)
  apply makeUltra _ _ (dUsual M)
  · rcases pair (Q M) with t | t
    · exact t
    obtain ⟨_,u⟩ := baire t
    have b := (diff_spec _ _ _).mp u
    exact (b.2 b.1).elim
  · intro a
    obtain ⟨_,k⟩ := baire a
    exact M.empty_spec _ k
  · exact fun _ _ _ a b l => large_mono (large_and a b) fun _ j => l _ j.1 j.2
  · exact pair
end IU882.Baire
