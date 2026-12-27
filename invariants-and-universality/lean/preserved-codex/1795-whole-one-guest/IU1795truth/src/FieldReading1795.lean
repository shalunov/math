import LineReading1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Forcing
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary IU1795.Ordinary.Fourth IU1795.Ordinary.Weight
open IU1795.Ordinary.Normalize IU1795.Ordinary.Cauchy IU1795.Ordinary.Scalar
open IU1795.Ordinary.Banach IU1795.Ordinary.Density
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O : S.{u}}

variable {s : Scene M B} {a b c i j k z f X e m r o D Z K T : S.{u}}
  {d g : Weight.Raw.{u}}
set_option maxHeartbeats 1600000

variable {L : Line s.V s.N X} (ops : Operations L)

theorem readBox {F : ℝ → ℝ → ℝ} (h : Continuous (fun z : ℝ × ℝ => F z.1 z.2))
    (u : a ∈ X) (v : b ∈ X) (w : z ∈ X) :
    Here.boxRead s F a b z ↔ L.val z = F (L.val a) (L.val b) := by
  have eq (q : ℚ) : (∃ i j k t : ℚ, rat s.N i ∈ a ∧ rat s.N j ∉ a ∧ rat s.N k ∈ b ∧
      rat s.N t ∉ b ∧ Scalar.Test F i j k t q) ↔ (q:ℝ) < F (L.val a) (L.val b) := by
    constructor
    · rintro ⟨i,j,k,t,x,y,r,p,test⟩
      exact test _ _ (((L.reads _ u).2 _).mp x).le
        (le_of_not_gt (fun l => y (((L.reads _ u).2 _).mpr l)))
        (((L.reads _ v).2 _).mp r).le (le_of_not_gt (fun l => p (((L.reads _ v).2 _).mpr l)))
    intro l
    obtain ⟨i,j,k,t,x,y,r,p,test⟩ := rectangleTest (F := F) h.continuousAt l
    exact ⟨i,j,k,t,((L.reads _ u).2 _).mpr x,fun e => y.not_gt (((L.reads _ u).2 _).mp e),
      ((L.reads _ v).2 _).mpr r,fun e => p.not_gt (((L.reads _ v).2 _).mp e),test⟩
  exact ⟨fun r => (L.reads _ w).unique ⟨(L.reads _ w).1,fun q => (r q).trans (eq q)⟩,
    fun r q => ((L.reads _ w).2 q).trans (by rw [r]; exact (eq q).symm)⟩

theorem readOp {P : S.{u}} {F : ℝ → ℝ → ℝ} (h : Continuous (fun z : ℝ × ℝ => F z.1 z.2))
    (hp : P ∈ s.V) (sq : squareSet X P) (op : Op L P f F) : Here.realOp s F X f :=
  ⟨(readBinary L.inside).mpr ⟨P,hp,sq,op.2.1⟩,fun _ a _ b _ z e =>
    (readBox (L := L) h a b z).mpr (op.2.2 _ _ _ e)⟩

theorem readField (c : Frame s.V s.m) :
    Here.field s X ops.order ops.rational ops.plus ops.times ops.powers := by
  obtain ⟨_,q⟩ := rationalComparison ops c
  refine ⟨readLine q L,⟨ops.fn,?_⟩,?_,readSuprema ops,
    readOp (continuous_fst.add continuous_snd) ops.square ops.pairs ops.add,
    readOp (continuous_fst.mul continuous_snd) ops.square ops.pairs ops.mul,
    readOp continuousPower ops.square ops.pairs ops.pow⟩
  · intro a x hx t b
    exact ((L.reads _ hx).2 b).trans (by rw [ops.atRat a _ t]; exact Rat.cast_lt)
  intro a u b v
  rw [ops.lt.2 a b,and_iff_right u,and_iff_right v]
  exact (lessIff L u v).symm

end IU1795.Forcing
end
