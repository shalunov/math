import IU881Witness
/-! Dyadic error estimates in the original subset-word law. -/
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

open IU821FO
variable {p q : Real M → Prop}

def estimate (k : N M) (p : Real M → Prop) :=
  ∃ O, budget M O k ∧ ∀ z : Real M, ¬ p z → ∃ n, hit M O z.v n

theorem estimateD {p : Γ → Real M → Prop} (t : Num A i)
    (d : D A.up (fun z => p z.1 (view M z.2))) :
    D A (fun z => estimate (i z) (p z)) := by
  apply D.ex; apply D.and (budgetD (V.last _) t.up)
  apply allR; apply D.imp
  · exact (d.pull (r:=fun z : (Γ × M.obj) × M.obj => (z.1.1,z.2))
      (fun _ e => by
        rcases e with h|⟨f,h,rfl⟩
        · exact .inl (by rw [h])
        · exact .inr ⟨_,.inr ⟨_,h,rfl⟩,rfl⟩)).neg
  apply D.exN
  exact hitD (V.last _).up.up (RV.view (V.last _)).up.v (Num.norm (V.last _))

theorem estimate.mono (d : estimate k p) (e : ∀ z, p z → q z) : estimate k q := by
  obtain ⟨O,b,g⟩ := d
  exact ⟨O,b,fun z t => g z (fun u => t (e z u))⟩

theorem estimate.inter (h : estimate (S k) p) (g : estimate (S k) q) :
    estimate k fun z => p z ∧ q z := by
  obtain ⟨O,ho,u⟩ := h
  obtain ⟨P,hp,v⟩ := g
  refine ⟨_,budget_union ho hp,fun z hn => ?_⟩
  by_cases e : p z
  · obtain ⟨n,s,hs,w⟩ := v z fun a => hn ⟨e,a⟩
    exact ⟨n,s,cup_mem.mpr (.inr hs),w⟩
  · obtain ⟨n,s,hs,w⟩ := u z e
    exact ⟨n,s,cup_mem.mpr (.inl hs),w⟩

theorem estimate.all {F : N M → Real M → Prop} (ad : AD M)
    (d : dataD F) (h : ∀ n, estimate (S (plus k n)) (F n)) :
    estimate k (fun z => ∀ n, F n z) := by
  have ex (n) : ∃ c, qualifies F k n c := by
    obtain ⟨O,b,e⟩ := h n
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

theorem estimate_stage {U : Real M} (h : Fair M (OpenAt U 0)) (k : N M) :
    ∃ m, estimate k (stage U 0 m) := by
  obtain ⟨m,E,b,t⟩ := truncate_open U (S k)
  have v : estimate (S k) (fun z => ¬OpenAt E (S k) z) :=
    ⟨_,numeric_bound b,fun z e => from_open (not_not.mp e)⟩
  exact ⟨m,((show estimate (S k) _ from h _).inter v).mono fun z e =>
    (t _ e.1).resolve_right e.2⟩

end IU881.Freeze
