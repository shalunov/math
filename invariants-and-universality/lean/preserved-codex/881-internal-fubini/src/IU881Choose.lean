import IU881SectionMap
/-! Internal countable choice of codes, via one winning cone.
An index missing its witness below every sufficiently high degree
is impossible. A common bound lets us take least program numbers. -/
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


def dataD (p : N M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M},
    Num A i → RV A x → D A fun t => p (i t) (x t)

def misses (M : Model.{u}) (p : N M → Real M → Prop) :=
  cut M (cross M M.omega (degrees M)) fun z =>
    ¬ ∃ y : Real M, below M (degree y) (second M z) ∧ p (asN M (first M z)) y

variable {p : N M → Real M → Prop}

theorem miss_mem (dp : dataD p) (n : N M) (x : Real M) :
    M.mem (M.ordered n.v (degree x)) (misses M p) ↔
    ¬ ∃ y : Real M, TLe y x ∧ p n y := by
  have d : D (base M) fun z =>
      ¬ ∃ y : Real M, below M (degree y) (second M z) ∧ p (asN M (first M z)) y := by
    apply D.neg; apply D.exR; apply D.and
    · exact belowD (V.degree (RV.view (V.last _))) (secondV (V.root M).up)
    · exact dp (Num.norm (firstV (V.root M).up)) (RV.view (V.last _))
  unfold misses
  rw [mem_cut _ d,and_iff_right (in_cross n.ok (in_degrees _)),fst_pair,snd_pair,asN_v]
  simp only [below_deg]

theorem shared_oracle (ad : AD M) (dp : dataD p) (h : ∀ n, ∃ y, p n y) :
    ∃ x : Real M, ∀ n, ∃ y, TLe y x ∧ p n y := by
  rcases uniform_position ad (misses M p) with ⟨n,c,u⟩|⟨x,u⟩
  · obtain ⟨y,t⟩ := h n
    exact ((miss_mem dp n (join c y)).mp (u _ (join_l _ _)) ⟨y,join_r _ _,t⟩).elim
  · exact ⟨x,fun n => Classical.byContradiction fun no =>
      u _ (TLe.refl _) n ((miss_mem dp n x).mpr no)⟩

open IU823FO.Machine

def chosen (p : N M → Real M → Prop) (x : Real M) (n : N M) :=
  downReal M x (pick (0 : N M) (Smallest (fun i => p n (downReal M x i))))

theorem chosenV (dp : dataD p) (x : Real M) (hn : Num A i) :
    RV A fun t => chosen p x (i t) := by
  apply downV (RV.const _)
  apply Num.pick
  apply D.and
  · exact dp hn.up (downV (RV.const _) (Num.norm (V.last _)))
  · apply D.allN; apply D.imp; · fd
    exact (dp hn.up.up (downV (RV.const _) (Num.norm (V.last _)))).neg

theorem choose_reals (ad : AD M) (dp : dataD p) (h : ∀ n, ∃ y, p n y) :
    ∃ G, ∀ n : N M, p n (view M (read M G n.v)) := by
  obtain ⟨x,hx⟩ := shared_oracle ad dp h
  have v := (chosenV dp x (Num.norm (V.root M))).v
  refine ⟨graphOn M M.omega (fun z => (chosen p x (asN M z)).v),fun n => ?_⟩
  rw [rd_graph v n.ok,asN_v,view_eq]
  obtain ⟨y,u,t⟩ := hx n
  obtain ⟨l,rfl⟩ := down_surj u
  obtain ⟨k,e⟩ := least (P:=fun k => p n (downReal M x k))
    (dp (Num.const _) (downV (RV.const _) (Num.norm (V.root _)))) ⟨l,t⟩
  unfold chosen
  rw [pick_spec e (fun _ a => Smallest.eq a e)]
  exact e.1
end IU881.Freeze
