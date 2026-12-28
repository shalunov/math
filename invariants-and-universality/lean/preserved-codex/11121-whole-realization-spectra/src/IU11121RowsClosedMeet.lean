import IU11121RowsSurvivorBound
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {R : V.obj} {side : Bool}

open IU11121 (PosRat RatLT)
variable {z₀ z₁ l₀ r₀ l₁ r₁ l₂ r₂ : V.obj}

variable {d₀ d₁ w₀ w₁ U₀ U₁ : V.obj}

theorem field_complements (law : Data V J Z b c g μ) (mf : V.Map f V.omega c) :
    ∃ t, V.Map t V.omega c ∧ ∀ i, V.mem i V.omega →
      IU11121.Diff V.toSets Z (V.app f i) (V.app t i) := by
  obtain ⟨R,rr⟩ := V.relate V.omega c (push Z (V.env f))
    (fun z => ∃ a, V.atPair (z 3) (z 0) a ∧ IU11121.Diff V.toSets (z 2) a (z 1))
    (by unfold IU11121.Diff;sets16410)
  change V.Rel V.omega c R (fun i s => ∃ a, V.atPair f i a ∧ IU11121.Diff V.toSets Z a s) at rr
  obtain ⟨t,mt,e⟩ := select rr (by
    intro i mi
    obtain ⟨a,d⟩ := difference V.laws Z (V.app f i)
    exact ⟨a,(law.led.1 _).mpr (local_diff (local_full V J Z)
      ((law.led.1 _).mp (mf.2 _ mi).1) d),_,(mf.2 _ mi).2,d⟩)
  refine ⟨t,mt,?_⟩
  intro i mi
  obtain ⟨a,h,d⟩ := e _ mi
  rw [map_at mf h]
  exact d

theorem ProductClosed.approx (cl : ProductClosed V Z c A) (law : Data V J Z b c g μ) :
    ∃ f, V.Map f V.omega c ∧ Descending V f ∧ Infimum V f A := by
  obtain ⟨O,⟨t,mt,inc,un⟩,df⟩ := cl
  obtain ⟨f,mf,d⟩ := field_complements law mt
  refine ⟨f,mf,?_,?_⟩
  · intro i mi x mx
    obtain ⟨m,no⟩ := (d _ (V.laws.infinity.1.2 _ mi) _).mp mx
    exact (d _ mi _).mpr ⟨m,fun h => no (inc _ mi _ h)⟩
  intro x
  rw [df,un]
  constructor
  · exact fun h i mi => (d _ mi _).mpr ⟨h.1,fun m => h.2 ⟨i,mi,m⟩⟩
  intro hit
  refine ⟨((d _ V.laws.infinity.1.1 _).mp (hit _ V.laws.infinity.1.1)).1,?_⟩
  rintro ⟨i,mi,m⟩
  exact ((d _ mi _).mp (hit i mi)).2 m

theorem closed_meet (law : Data V J Z b c g μ) (mf : V.Map f V.omega c)
    (dec : Descending V f) :
    ∃ A, V.mem A b ∧ ProductClosed V Z c A ∧ Infimum V f A ∧
      (∀ z, IU11121.Cut V.toSets z → (∀ i, V.mem i V.omega → V.sub z (V.app μ (V.app f i))) →
        V.sub z (V.app μ A)) ∧
      ∀ U, V.mem U c → V.sub A U → ∃ i, V.mem i V.omega ∧ V.sub (V.app f i) U := by
  obtain ⟨t,mt,d⟩ := field_complements law mf
  have inc : IU11121.Inc V.toSets t := by
    intro i mi x mx
    obtain ⟨m,no⟩ := (d _ mi _).mp mx
    exact (d _ (V.laws.infinity.1.2 _ mi) _).mpr ⟨m,fun h => no (dec _ mi _ h)⟩
  obtain ⟨O,u⟩ := V.cut Z (push V.omega (V.env t))
    (fun z => ∃ i a, V.mem i (z 1) ∧ V.atPair (z 2) i a ∧ V.mem (z 0) a) (by sets16410)
  have un : IU11121.UnionSeq V.toSets t O := by
    intro x
    rw [u]
    constructor
    · rintro ⟨_,i,a,mi,m,h⟩
      exact ⟨i,mi,by rw [map_at mt (show V.atPair t i a from m)];exact h⟩
    rintro ⟨i,mi,h⟩
    exact ⟨((d _ mi _).mp h).1,_,_,mi,(mt.2 _ mi).2,h⟩
  obtain ⟨A,df⟩ := difference V.laws Z O
  have op : Opens V c O := ⟨t,mt,inc,un⟩
  have ma := law.diff law.alg.2.1.2.1 (opens_event law.alg law.led.1 op) df
  refine ⟨A,ma,⟨O,op,df⟩,?_,?_,?_⟩
  · intro w
    rw [df,un]
    constructor
    · rintro ⟨mw,no⟩ i mi
      exact Classical.byContradiction fun n => no ⟨i,mi,(d _ mi _).mpr ⟨mw,n⟩⟩
    intro hit
    refine ⟨law.sub (law.field (mf.2 _ V.laws.infinity.1.1).1) _ (hit _ V.laws.infinity.1.1),?_⟩
    rintro ⟨i,mi,h⟩
    exact ((d _ mi _).mp h).2 (hit i mi)
  · intro z cz val
    have mb : V.Map t V.omega b := ⟨mt.1,fun _ m => ⟨law.field (mt.2 _ m).1,(mt.2 _ m).2⟩⟩
    exact tail_bound law mb inc un df cz fun i mi =>
      ⟨_,law.field (mf.2 _ mi).1,fun _ l => ((d _ mi _).mp l).2,val _ mi⟩
  intro U mu sub
  obtain ⟨D,du⟩ := difference V.laws Z U
  obtain ⟨n,mn,cover⟩ := compact law.alg.1
    (local_diff (local_full V J Z) ((law.led.1 _).mp mu) du) mt
    (fun _ m => (law.led.1 _).mp (mt.2 _ m).1) (by
      intro w mw
      obtain ⟨m,no⟩ := (du _).mp mw
      exact (un _).mp (Classical.byContradiction fun n => no (sub _ ((df _).mpr ⟨m,n⟩))))
  refine ⟨n,mn,?_⟩
  intro w mw
  by_contra no
  obtain ⟨i,mi,hit⟩ := cover _ ((du _).mpr ⟨law.sub (law.field (mf.2 _ mn).1) _ mw,no⟩)
  exact ((d _ mn _).mp (inc_all mt inc mn mi _ hit)).2 mw

end
end IU11121.Spectra.FreshRows
