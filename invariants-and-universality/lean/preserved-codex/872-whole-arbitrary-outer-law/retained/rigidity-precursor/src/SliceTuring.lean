import SliceCompiler
namespace IU872.ZF.To823
open IU823FO Ops.Model
noncomputable section
universe u
variable {X : Type u} {E : X → X → Prop} (z : ZFAD E)
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
variable {o : X}
local notation "ℕₘ" => N (face z)
local notation "ℬ" => BN z.ops
local notation "ℛ" => z.model.BR o
local notation "H" => z.model

theorem compiled_graph {t : Fn (face z)} {s : X} (a : Graph t s) :
    Compiled z o t ↔ z.model.TuringLe s o := by
  constructor
  · rintro ⟨r,e⟩
    have u : runs z r = t := funext (fun i => bn_inj z (e i))
    have g := runs_graph z r
    rw [u] at g
    exact g.eq a ▸ r.rt.2
  · intro h
    let r : z.model.BR o := ⟨s,z.model.space_iff.mp (graph_fun z a),h⟩
    exact ⟨r,fun i => r.eq _ _ ((graph_app z a i _).mpr rfl)⟩

theorem compiled_of_computes {y t : Fn (face z)}
    (r : Compiled z o y) (h : Computes y t) : Compiled z o t := by
  let M := z.ops
  obtain ⟨W,w⟩ := z.model.sep (z.model.space M.N M.N) (fun f => z.model.TuringLe f o)
    (Ops.FO.subst₂ (p:=z.model.TuringLe) z.model.turing_fo .root .c)
  have tab : ∀ f, Table (M:=face z) W f → Compiled z o f := by
    rintro f ⟨s,hs,g⟩
    exact (compiled_graph z g).mpr ((w _).mp hs).2
  apply tab
  apply h.2
  rintro g ⟨s,a⟩ c
  exact ⟨s,(w _).mpr ⟨graph_fun z a,(compiled_graph z a).mp
    (compile_instruction z r tab c)⟩,a⟩

theorem native_of_tle {a b : Real (face z)} {x y : X}
    (u : Reads z a x) (v : Reads z b y) (h : TLe a b) :
    z.model.TuringLe x y :=
  (compiled_graph z (reads_graph z u)).mp (compiled_of_computes z
    ((compiled_graph z (reads_graph z v)).mpr (z.model.turing_refl y)) h)

theorem order_mono {D q L d e t s : X} (obj : z.model.Degrees D q L)
    {a b : Real (face z)} (u : Reads z a t) (v : Reads z b s)
    (td : z.ops.App q t d) (se : z.ops.App q s e) (h : TLe a b) :
    z.ops.App L d e := (obj.order _ _ _ _ td se).mpr (native_of_tle z u v h)
end
end IU872.ZF.To823
