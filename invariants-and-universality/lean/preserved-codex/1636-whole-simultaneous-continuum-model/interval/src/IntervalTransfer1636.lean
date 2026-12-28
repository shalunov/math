import IntervalObserve1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}

namespace Multiplication
variable {μ ν : V.obj → V.obj → V.obj}
open scoped Classical
namespace Seed
variable (s : Seed V)

def send (f i : V.obj) := packet V
  (V.ev f (s.leftP i))
  (V.ev f (s.zeroP i))
  (V.ev f (s.rightP i))
  (V.ev f (s.endW i))
  (V.ev f (s.endU i))
  (V.ev f (s.ctrlA i))
  (V.ev f (s.ctrlC i))
  (V.ev f (s.ctrlT i))

theorem sendDF (f : V.obj) : InternalFn V (s.send f) := by
  intro _ 𝒞 _ d
  have l := DF.const 𝒞 f
  exact ((((l.ev (s.leftP_df d)).ordered (l.ev (s.zeroP_df d))).ordered ((l.ev (s.rightP_df d)).ordered (l.ev (s.endW_df d)))).ordered (((l.ev (s.endU_df d)).ordered (l.ev (s.ctrlA_df d))).ordered ((l.ev (s.ctrlC_df d)).ordered (l.ev (s.ctrlT_df d)))))

theorem transfer (h : s.Has Y) (w : OnSet V Y s.prod) (b : Embeds V Y s.prod H f) :
    (tasks V).Seen H s.F (s.send f) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact packet_mem (ev_mem b.map (h.leftP _ hi))
      (ev_mem b.map (h.zeroP _ hi))
      (ev_mem b.map (h.rightP _ hi))
      (ev_mem b.map (h.endW _ hi))
      (ev_mem b.map (h.endU _ hi))
      (ev_mem b.map (h.ctrlA _ hi))
      (ev_mem b.map (h.ctrlC _ hi))
      (ev_mem b.map (h.ctrlT _ hi))
  · intro i j hj ij
    have hi := (inf_two V).1.1.1 _ hj _ ij
    simp only [tasks,send,packet,datum,P₀,c₀,c₁,c₂,Z₀,Z₁,W₀,U₀,hard,soft,arg,res,π₀_pair,π₁_pair]
    constructor
    · intro l
      rw [←b.hom (h.leftP _ hi) (h.ctrlA _ hj),s.left_task ij l]
    intro l
    rw [←b.hom (h.leftP _ hj) (h.ctrlC _ hi),←b.hom (h.ctrlA _ hi) (h.endW _ hj),
      ←b.hom (h.ctrlC _ hi) (h.endW _ hj),←b.hom (h.endU _ hj) (h.ctrlT _ hi),
      s.right_task ij l,s.end_task,s.end_task' hj ij l]
    exact ⟨rfl,rfl,rfl⟩
  intro i j k hk jk ij u
  have hj := (inf_two V).1.1.1 _ hk _ jk
  have hi := (inf_two V).1.1.1 _ hj _ ij
  simp only [tasks,send,packet,datum,P₀,Z₀,Z₁,W₀,U₀,hard,soft,arg,res,π₀_pair,π₁_pair]
  rw [←b.hom (h.leftP _ hi) (h.endU _ hk),←b.hom (h.leftP _ hj) (h.endU _ hk),
    ←b.hom (h.zeroP _ hi) (h.endW _ hk),←b.hom (h.rightP _ hj) (h.endW _ hk),s.same hk jk ij u]
  refine ⟨rfl,fun e => s.different hk jk ij u ?_⟩
  exact ev_inj b.map b.inj (w (h.zeroP _ hi) (h.endW _ hk)) (w (h.rightP _ hj) (h.endW _ hk)) e

end Seed
end Multiplication
end Interval
end IU1636.Relative
