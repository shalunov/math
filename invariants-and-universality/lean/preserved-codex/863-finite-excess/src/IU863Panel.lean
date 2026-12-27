import IU863Cluster
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Prefix
variable {G : M.obj} {C E U a b r : Real M} {n m j : N M}

def out (G : M.obj) (a : Real M) := view M (read M G a.v)
def recd (G : M.obj) (a : Real M) (i : N M) := col (out G a) i
def label (G : M.obj) (C E a : Real M) (i : N M) :=
  Chart.tag G C E a (recd G a i) i

theorem outD (G : M.obj) (u : RV A x) :
    RV A (fun t => out G (x t)) := RV.view ((V.const _).rd u.v)
theorem recdD (G : M.obj) (u : RV A x) {i : Γ → N M} (v : Num A i) :
    RV A (fun t => recd G (x t) (i t)) := colD (outD G u) v
theorem labelD (G : M.obj) (C E : Real M) (u : RV A x) {i : Γ → N M} (v : Num A i) :
    Num A (fun t => label G C E (x t) (i t)) :=
  Chart.tagD _ _ _ u (recdD _ u v) v

theorem out_eq (d : Borel G C) (v : Rel G a b) : out G a = b := by
  have t : read M G a.v = b.v := by
    apply pick_spec (p:=M.atPair G a.v) v
    intro z u
    obtain ⟨x,y,e,_⟩ := (d.1 _).mp u
    obtain ⟨w,t⟩ := op_inj (M:=M) e
    subst z
    exact d.2.2 a y b u v
  rw [out,t,view_eq]
theorem out_rel (d : Borel G C) (a : Real M) : Rel G a (out G a) := by
  obtain ⟨b,v⟩ := d.2.1 a
  rwa [out_eq d v]
theorem tagged (d : Borel G C) (p : Good E a) (v : j < n) :
    Tagged E G n a (recd G a j) j := ⟨p,v,_,out_rel d _,rfl⟩

def Numeric (M : Model.{u}) (f : Real M → Fn M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} {i : Γ → N M},
    RV A x → Num A i → Num A (fun t => f (x t) (i t))

variable {I : Real M → Fn M}

def panel (G : M.obj) (C E : Real M) (I : Real M → Fn M) (a : Real M) (k : N M) :=
  cp (bit (recd G a (lo k)) (hi k)) (cp (label G C E a (lo k)) (I a (lo k)))
theorem panelD (G : M.obj) (C E : Real M) (h : Numeric M I) :
    Numeric M (panel G C E I) :=
  fun x i => (bitD (recdD _ x i.lo) i.hi).cp ((labelD _ _ _ x i.lo).cp (h x i.lo))

def TableGraph (G : M.obj) (C E : Real M) (I : Real M → Fn M) (R : M.obj) :=
  ∀ a y, Rel R a y → ∀ i j, bit y (cp i j) = 1 ↔ panel G C E I a i = j

theorem panel_graph (G : M.obj) (C E : Real M) (h : Numeric M I) :
    ∃ R, Total M R ∧ TableGraph G C E I R := by
  let P := panel G C E I
  have d : Numeric M P := panelD G C E h
  have t (a : Real M) : Inside (codeFn (P a)) := by
    let i := Num.norm (V.root M)
    exact graph_exists (Num.cond ((d (RV.const a) i.lo).eq i.hi) (Num.const _) (Num.const _))
  let r := fun a => (code (P a)).v
  have u : Field r := by
    apply graph_field
    let i := Num.norm (V.last (base M))
    exact (FnV.tape (t:=fun a => codeFn (P (view M a)))
      (Num.cond ((d (RV.view (V.root _)).up i.lo).eq i.hi) (Num.const _) (Num.const _))).v
  obtain ⟨R,z⟩ := u
  refine ⟨R,fun a => ⟨code (P a),(z _).mpr ⟨a,rfl⟩⟩,fun a y e i j => ?_⟩
  obtain ⟨b,w⟩ := (z _).mp e
  obtain ⟨l,g⟩ := op_inj (M:=M) w
  have v : y = code (P b) := Real.ext g
  rw [v,Real.ext l,code,(t _).bit_tape,codeFn,lo_cp,hi_cp]
  change bool (if P b i = j then 1 else 0) = 1 ↔ P b i = j
  by_cases f : P b i = j <;> simp [f,Ne.symm nz]

/-- One closed part suffices at a specified dyadic accuracy. -/
theorem panel_piece (ad : AD M) (G : M.obj) (C E : Real M) (h : Numeric M I)
    (k : N M) : ∃ U W : Real M, Thin (OpenAt U 0) k ∧
      ∀ a, ¬OpenAt U 0 a → ∀ i j, OpenAt W (cp i j) a ↔ panel G C E I a i = j := by
  obtain ⟨R,t,z⟩ := panel_graph G C E h
  obtain ⟨D,g⟩ := best_pieces ad R
  let i := S (exponent (S k) 0)
  let U := entry M D i
  obtain ⟨W,w⟩ := (g i).1
  refine ⟨U,W,?_,fun a u m y => ?_⟩
  · obtain ⟨H,l⟩ := real_choice (P:=fun _ b => b.v = U.v) ad
      (fun _ v => v.v.eq (V.const _)) (fun _ => ⟨U,rfl⟩)
    apply Classical.byContradiction
    intro q
    have b : ¬Thin (Residual M H) k := by
      intro e
      exact q (e.sub (fun a r j => by unfold Env; rwa [Real.ext (l j)]))
    obtain ⟨B,p,r⟩ := closed_inside ad b
    obtain ⟨L,u,v,d⟩ := positive_piece ad t p
    obtain ⟨X,x,e⟩ := shrink U 0 0 (openR L 0) (openO _ _)
    have f (a) (aL : ¬OpenAt L 0 a) : OpenAt U 0 a := by
      have y := r a (d a aL) 0
      unfold Env at y
      rwa [Real.ext (l 0)] at y
    apply (large_iff _ _).mp u
    exact (approximate_thin (g i) (merge (g i).1 v f e) x).sub
      fun a j => ⟨f _ j,fun m => j ((e _).mp m).2⟩
  · obtain ⟨b,v,r⟩ := w a u
    exact (r _).symm.trans (z a b v m y)

def ConstantNear (P : Real M → Prop) (f : Real M → N M) :=
  ∀ a, P a → ∃ m, ∀ b, P b → Agree a b m → f a = f b

def Domain (U : Real M) (k : N M) (a : Real M) := ¬OpenAt U k a

theorem panel_domain (ad : AD M) (G : M.obj) (C : Real M) (e : Small E)
    (h : Numeric M I) (k : N M) :
    ∃ U : Real M, Bound U k ∧ (∀ a, Domain U k a → Good E a) ∧
      ∀ i, ConstantNear (Domain U k) (fun a => panel G C E I a i) := by
  obtain ⟨V,W,v,u⟩ := panel_piece ad G C E h (S k)
  have l : Thin (OpenAt E (S k)) (S k) := ⟨E,e _,fun _ => id⟩
  obtain ⟨U,t,d⟩ := v.either l
  have r (a) (p : Domain U k a) : ¬ OpenAt V 0 a := fun y => p (d a (.inl y))
  refine ⟨U,t,fun a p x => p (d a (.inr (x _))),fun i a p => ?_⟩
  obtain ⟨m,y⟩ := openO _ _ a ((u a (r a p) i _).mpr rfl)
  exact ⟨m,fun b q g => ((u b (r b q) _ _).mp (y b g)).symm⟩
end Prefix

end IU863.Labels
end
