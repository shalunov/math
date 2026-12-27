import IU883Comparisons
open IU16410 IU823FO IU823FO.Machine IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
universe u
namespace IU883.Global
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l : Γ → N M} {a b : Γ → Real M} {f g : Γ → M.obj}
variable {x y z w : Real M} {p n m r s t : N M} {F G : M.obj}

variable {L R D₀ D₁ : M.obj} {c d e : Real M} {X : Event M}

def first (X : Event M) : Event M := fun i x => Smallest (fun j => X j x) i
def success (X : Event M) (x : Real M) := ∃ i, X i x
def index (X : Event M) (x : Real M) := pick (0 : N M) fun i => first X i x

theorem Borel.first (h : Borel X) : Borel (Global.first X) := by
  have b : Borel (fun (i : N M) _ => hi i < lo i) := by
    apply Borel.basic
    · intro Δ B j z l' _; exact l'.hi.lt l'.lo
    · exact fun _ _ t => ⟨0,fun _ _ => t⟩
  apply (h.and (b.and h.right).neg.all).congr
  intro i x
  simp only [Global.first,Smallest,lo_cp,hi_cp]
  exact and_congr_right fun _ => forall_congr' fun _ => not_and

theorem Borel.success (h : Borel X) : Borel (fun _ x => Global.success X x) := by
  apply h.right.any.congr
  intro i x; simp only [hi_cp,Global.success]

theorem index_eq (h : first X p x) : index X x = p :=
  pick_spec h (fun _ t => Smallest.eq t h)

theorem index_first (h : Borel X) (s' : success X x) : first X (index X x) x := by
  obtain ⟨i,e⟩ := Machine.least (P:=fun i => X i x)
    (h.definable (Num.norm (V.root M)) (RV.const x)) s'
  rw [index_eq (X:=X) (x:=x) e]; exact e

theorem index_num (h : Borel X) (v : RV A a) : Num A (fun t => index X (a t)) := by
  apply Num.pick (r:=fun t i => first X i (a t))
  exact h.first.definable (Num.norm (V.last _)) v.up

def leftRow (L : M.obj) (q : Real M) := Causal.rowZero (actOn L q)
def rightRow (L : M.obj) (q : Real M) := Causal.rowOne (actOn L q)
def Distinct (L : M.obj) (q : Real M) := degree (leftRow L q) ≠ degree (rightRow L q)
def Valid (L R : M.obj) (x q : Real M) :=
  M.mem q.v R ∧ degree q = degree x ∧ Distinct L q
def Candidate (L R : M.obj) : Event M :=
  fun i x => Total x i ∧ Valid L R x (result x i)

theorem left_chart (l' : Coded M L c) (d' : Causal.Realization M Causal.rowZero D₀ d) :
    Chart (fun i x => Total x i) (fun i x => leftRow L (result x i)) :=
  ((program_chart M).map l').post d'

theorem right_chart (l' : Coded M L c) (e' : Causal.Realization M Causal.rowOne D₁ e) :
    Chart (fun i x => Total x i) (fun i x => rightRow L (result x i)) :=
  ((program_chart M).map l').post e'

theorem candidate_borel (l' : Coded M L c) (r' : ClosedRange M R)
    (d' : Causal.Realization M Causal.rowZero D₀ d)
    (e' : Causal.Realization M Causal.rowOne D₁ e) : Borel (Candidate L R) := by
  have h := total_borel M
  have a' := (program_chart M).closedRange h r'
  have b' := (program_chart M).same (.id _) h
  have z' := (left_chart l' d').same (right_chart l' e') h
  apply (a'.and (b'.and z'.neg)).congr
  intro i x
  simp only [Candidate,Valid,Distinct]
  by_cases t' : Total x i <;> simp [t']

theorem valid_success (v : Valid L R x y) : success (Candidate L R) x := by
  obtain ⟨i,o⟩ := (enumerates x y).mp ((degree_eq _ _).mp v.2.1).1
  obtain ⟨t',e'⟩ := (out_iff _ _ _).mp o
  exact ⟨i,t',by rwa [e']⟩

theorem valid_move (v : Valid L R x y) (h : degree x = degree z) : Valid L R z y :=
  ⟨v.1,v.2.1.trans h,v.2.2⟩

theorem success_move (s' : success (Candidate L R) x) (h : degree x = degree z) :
    success (Candidate L R) z :=
  let ⟨_,_,v⟩ := s'
  valid_success (valid_move v h)

end IU883.Global
