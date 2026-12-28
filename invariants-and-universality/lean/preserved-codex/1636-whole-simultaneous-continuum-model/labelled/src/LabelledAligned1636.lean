import LabelledOrder1636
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
namespace Labelled
open Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}
variable {C' : Layout P X Y}
variable {R' : Free P}
variable {lie : Bool} {G': Space s}

theorem align (h : V.Next V.omegaTwo T) (u : V.AtMost P.X V.omegaTwo) (c : Interpolation.Sub P C) :
    ∃ J f, Aligned P T J f C := by
  obtain ⟨Y,q,g,b⟩ := room h
  obtain ⟨f,m,r⟩ := fill (IU16410.ZFCModel.trans (sub_bound c.1) u) c.2.1
  obtain ⟨k,l,t⟩ := fill (IU16410.ZFCModel.trans u b) P.zero
  obtain ⟨w,v,e⟩ := V.func T P.X (fun i => if V.mem i V.omegaTwo then V.ev f i
      else if V.mem i Y then V.ev k i else P.O)
    (branch (by cells1634) (by cells1634) (branch (by cells1634) (by cells1634) (DF.const _ _))) (by
      intro i _
      split
      · exact c.1 _ (ev_mem m (by assumption))
      split
      · exact ev_mem l (by assumption)
      exact P.zero)
  have y (i) (a : V.mem i V.omegaTwo) : V.ev w i = V.ev f i := by
    rw [e _ (h.1.1.1 _ h.2.1 _ a),ite_eq_left a]
  obtain ⟨J,s,p⟩ := basis_of_cover (P:=P) h.1.1 v (by
    intro x j
    obtain ⟨i,a,n⟩ := t _ j
    exact ⟨i,q _ a,by rw [e _ (q _ a),ite_eq_right (g _ a),ite_eq_left a,n]⟩)
  refine ⟨_,_,s,sparse s u,fun i a => ?_,?_,p⟩
  · rw [y _ a]
    exact ev_mem m a
  intro x j
  obtain ⟨i,a,n⟩ := r _ j
  exact ⟨i,a,(y _ a).trans n⟩

theorem Aligned.initial (a : Aligned P T J f C) (h : V.Next V.omegaTwo T)
    (l : Linear P Q α) (k : ∀ i, V.mem i J → V.mem i V.omegaTwo → α (V.ev f i) = Q.O) :
    ∀ ⦃x⦄, V.mem x C → α x = Q.O := by
  obtain ⟨U,z,d⟩ := Linear.kernel l
  obtain ⟨S,t⟩ := Interpolation.pivots P f V.omegaTwo
  have w := h.1.1.1 _ h.2.1
  have b (i) (m : V.mem i S) : V.mem (V.ev f i) U := by
    obtain ⟨y,p⟩ := (t _).mp m
    have c := (a.pivots _).mpr ⟨w _ y,p⟩
    exact (d _ (a.mem c)).mpr (k _ c y)
  intro x g
  obtain ⟨i,m,rfl⟩ := a.full x g
  exact (d _ (ev_mem a.vecs (w _ m))).mp (pivot_span (inf_two V).1.1 t U z b i m)

def Annihilates (P : Space s) (γ : V.obj → V.obj → V.obj) (x : V.obj) :=
  ∀ y, V.mem y P.X → γ x y = P.O ∧ γ y x = P.O

theorem radical (d : TripleFree P γ) :
    ∃ C, Interpolation.Sub P C ∧
    (∀ x, V.mem x C ↔ V.mem x P.X ∧ Annihilates P γ x) ∧
      ∀ ⦃x y⦄, V.mem x P.X → V.mem y P.X → V.mem (γ x y) C := by
  obtain ⟨C,w⟩ := V.defineSet P.X (Annihilates P γ)
    (DP.every ((DP.mem (DF.here _) (DF.const _ _)).imp
      ((DP.eq (d.df (DF.input _).up (DF.here _)) (DF.const _ _)).both
       (DP.eq (d.df (DF.here _) (DF.input _).up) (DF.const _ _)))))
  refine ⟨C,⟨fun _ h => ((w _).mp h).1,
    (w _).mpr ⟨P.zero,fun _ h => ⟨(d.left h).zero,(d.right h).zero⟩⟩,?_,?_⟩,w,
    fun _ _ a b => (w _).mpr ⟨(d.right a).into b,fun _ c => ⟨d.xyz a b c,d.zxy a b c⟩⟩⟩
  · intro x y h k
    obtain ⟨a,m⟩ := (w _).mp h
    obtain ⟨b,n⟩ := (w _).mp k
    refine (w _).mpr ⟨P.add a b,fun z c => ?_⟩
    rw [(d.left c).add a b,(d.right c).add a b,(m _ c).1,(m _ c).2,(n _ c).1,(n _ c).2,P.right P.zero]
    exact ⟨rfl,rfl⟩
  intro i x h k
  obtain ⟨a,m⟩ := (w _).mp k
  refine (w _).mpr ⟨P.smul h a,fun z c => ?_⟩
  rw [(d.left c).smul h a,(d.right c).smul h a,(m _ c).1,(m _ c).2,P.sz h]
  exact ⟨rfl,rfl⟩

end Labelled
end Interval
end IU1636.Relative
