import IU881Meet
/-! On one positive closed piece choose the entire equivalence class
of names of the output degree, with open certificates for both bit
values.  No global transversal is used. -/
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
variable {x y U C : Real M}

def representative (x : Real M) (n : N M) :=
  if degree (downReal M x n) = degree x then downReal M x n else x

theorem repV (u : RV A r) (v : Num A i) :
    RV A (fun z => representative (r z) (i z)) := by
  unfold RV representative
  simp only [apply_ite Real.v]
  exact V.ite ((V.degree (downV u v)).eq (V.degree u)) (downV u v).v u.v

theorem rep_degree (x : Real M) (i : N M) : degree (representative x i) = degree x := by
  unfold representative; split <;> first | assumption | rfl

theorem rep_complete (e : degree x = degree y) : ∃ i, representative x i = y := by
  obtain ⟨i,t⟩ := down_surj ((degree_eq _ _).mp e).2
  exact ⟨i,by rw [representative,t,ite_eq_left e.symm]⟩

def named (a H : M.obj) (x c : Real M) :=
  ∃ y : Real M, value M M.omega a H x = degree y ∧
    ∀ i j k, bit c (cp i (cp j k)) = 1 ↔ bit (representative y i) j = k

theorem namedD (a H : M.obj) (u : RV A r) (v : RV A s) :
    D A (fun t => named a H (r t) (s t)) := by
  apply D.exR
  have y := RV.view (V.last A)
  apply D.and ((outputD _ _ _ u.up).eq (V.degree y))
  apply D.allN; apply D.allN; apply D.allN
  have i := (Num.norm (V.last A.up)).up.up
  have j := (Num.norm (V.last A.up.up)).up
  have k := Num.norm (V.last A.up.up.up)
  exact ((bitV v.up.up.up.up (i.cp (j.cp k))).eq (Num.const 1)).iff
    ((bitV (repV y.up.up.up i) j).eq k)

def names (M : Model.{u}) (a H : M.obj) :=
  cut M (twoTapes M) fun z => named a H (view M (first M z)) (view M (second M z))

theorem names_at (a H : M.obj) (x c : Real M) :
    Rel (names M a H) x c ↔ named a H x c := by
  unfold Rel names
  rw [mem_cut _ (namedD a H (RV.view (firstV (V.root _))) (RV.view (secondV (V.root _)))),
    fst_pair,snd_pair,view_eq,view_eq,and_iff_right (show M.mem (M.ordered x.v c.v)
      (twoTapes M) from in_cross ((M.power_spec _ _).mpr x.sub) ((M.power_spec _ _).mpr c.sub))]

theorem names_total (h : Maps M (vectors M M.omega) (degrees M) H) (a : M.obj) :
    Total M (names M a H) := by
  intro x
  obtain ⟨y,e⟩ := (mem_degrees _).mp (h.2 _ (vector_in M.omega a x))
  have n := Num.norm (V.root M)
  obtain ⟨C,d⟩ := mark_set (fun i w => bit (representative y i) (lo w) = hi w)
    ((bitV (repV (RV.const y) n.lo) n.hi.lo).eq n.hi.hi)
  refine ⟨C,(names_at a H _ _).mpr ⟨y,e,fun i j k => ?_⟩⟩
  rw [← is_bit]
  exact (d i (cp j k)).trans (by rw [lo_cp,hi_cp])

def charts (a H : M.obj) (U C : Real M) :=
  ∀ x, ¬ OpenAt U 0 x → ∃ y : Real M, value M M.omega a H x = degree y ∧
    ∀ i j k, OpenAt C (cp i (cp j k)) x ↔ bit (representative y i) j = k

theorem chart_exists (ad : AD M) (h : Maps M (vectors M M.omega) (degrees M) H)
    (a : M.obj) : ∃ U C : Real M, ¬ Fair M (OpenAt U 0) ∧ charts a H U C := by
  obtain ⟨G,g⟩ := best_pieces ad (names M a H)
  have res := thin_to_fair (thin_residual ad (names_total h a) g)
  have v : ∃ i, ¬ Fair M (Env M G i) := by
    apply Classical.byContradiction; intro no
    have t := fair_all ad (p:=Env M G) (fun i x => envD G i x)
      (fun i => Classical.byContradiction fun c => no ⟨i,c⟩)
    exact proper M ((t.inter res).mono fun _ z => z.2 z.1)
  obtain ⟨i,b⟩ := v
  obtain ⟨C,d⟩ := (g i).1
  refine ⟨_,C,b,fun x hx => ?_⟩
  obtain ⟨c,t,u⟩ := d x hx
  obtain ⟨y,r,w⟩ := (names_at _ _ _ _).mp t
  exact ⟨y,r,fun j k l => (u _).symm.trans (w j k l)⟩

end IU881.Freeze
