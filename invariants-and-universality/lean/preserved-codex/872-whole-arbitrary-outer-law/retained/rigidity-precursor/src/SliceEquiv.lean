import SliceTrace
namespace IU872.ZF.To823
open IU823FO Classical
noncomputable section
universe u
variable {X : Type u} {E : X → X → Prop} (z : ZFAD E)
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
local notation "ℕₘ" => N (face z)
variable {o : Fn (face z)} {f g r t : X}

theorem partial_set : ∃ A, ∀ f, E f A ↔ z.ops.Partial f := by
  let M := z.ops
  obtain ⟨A,e⟩ := z.model.sep (M.pow (z.model.prod M.N M.N)) M.Partial
    (by unfold Ops.Partial; zf_form)
  exact ⟨A,fun f => (e _).trans ⟨And.right,fun h => ⟨z.model.pow.mpr
    (fun _ p => z.model.prod_iff.mpr (h.1 _ p)),h⟩⟩⟩

theorem closure_enum (ho : Inside o) :
    ∃ C, z.ops.ClosedRec z.model.pairTable C ∧
      ∀ f, E f C ↔ z.ops.Partial f ∧ EnumGraph o f := by
  obtain ⟨A,u⟩ := partial_set z
  obtain ⟨C,a⟩ := enum_carrier ho A
  have eq (f) : E f C ↔ z.ops.Partial f ∧ EnumGraph o f :=
    (a f).trans (and_congr_left fun _ => u f)
  refine ⟨C,?_,eq⟩
  intro t pt e
  refine (eq _).mpr ⟨pt,?_⟩
  rcases e with e|⟨f,g,hf,hg,e⟩|⟨f,hf,e⟩
  · exact enum_initial z e
  · obtain ⟨_,f'⟩ := (eq _).mp hf
    obtain ⟨p,g'⟩ := (eq _).mp hg
    rcases e with e|e|e
    · exact enum_pair z f' g' e
    · exact enum_comp z f' g' p e
    · exact enum_prim z f' g' e
  · obtain ⟨p,f'⟩ := (eq _).mp hf
    exact enum_search z p f' e

theorem tle_of_native {a b : Real (face z)} {x y : X}
    (u : Reads z a x) (v : Reads z b y) (h : z.model.TuringLe x y) : TLe a b := by
  have g := reads_graph z v
  have ho := show Inside (bit b) from ⟨y,g⟩
  obtain ⟨C,c,e⟩ := closure_enum z ho
  have fy := z.model.space_iff.mp (graph_fun z g)
  have hy : E y C := (e _).mpr ⟨⟨fy.1,fun _ _ _ => z.model.app_unique fy⟩,
    enum_of_computes g (Computes.self ho)⟩
  exact computes_of_enum (reads_graph z u) ((e _).mp (h C c hy)).2

theorem tle_iff {a b : Real (face z)} {x y : X}
    (u : Reads z a x) (v : Reads z b y) :
    TLe a b ↔ z.model.TuringLe x y :=
  ⟨native_of_tle z u v,tle_of_native z u v⟩

theorem order_iff {D q L d e x y : X} (obj : z.model.Degrees D q L)
    {a b : Real (face z)} (u : Reads z a x) (v : Reads z b y)
    (td : z.ops.App q x d) (se : z.ops.App q y e) :
    z.ops.App L d e ↔ TLe a b :=
  (obj.order _ _ _ _ td se).trans (tle_iff z u v).symm

theorem kernel_iff {D q L d e x y : X} (obj : z.model.Degrees D q L)
    {a b : Real (face z)} (u : Reads z a x) (v : Reads z b y)
    (td : z.ops.App q x d) (se : z.ops.App q y e) :
    d = e ↔ degree a = degree b :=
  (obj.kernel _ _ _ _ td se).trans
    (((and_congr (tle_iff z u v) (tle_iff z v u)).symm).trans (degree_eq _ _).symm)
end
end IU872.ZF.To823
