import IU11121RowsScaleStep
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

def RowGraph (V : ZFCModel.{0}) (k f ω₀ z : V.obj) :=
  (∃ u x, NatAdd V.toSets k (numeral V.toSets 4) u ∧ powerNat V.toSets V.two u x ∧
      V.atPair f z x) ∧
    ∀ i, V.mem i ω₀ → ∃ j a t, j = V.succ i ∧ V.atPair f i a ∧ V.atPair f j t ∧
      Growth V.toSets k a t ∧ t ≠ z

theorem dRowGraph (V : ZFCModel.{0}) (k f w z : Nat) :
    V.D (fun t => RowGraph V (t k) (t f) (t w) (t z)) := by
  unfold RowGraph
  repeat' first | apply dGrowth | apply liftNatAdd | apply liftpowerNat |
    apply tIndex | apply tTwo | apply tSucc | apply D.both | apply D.some |
    apply D.every | apply D.neg | apply D.imp | apply D.atom | apply D.atPair | apply D.succEq

theorem row_graph (mf : V.Map f V.omega V.omega) :
    RowGraph V k f V.omega V.empty ↔ RowScale V k f := by
  constructor
  · rintro ⟨⟨u,x,add,pow,at0⟩,h⟩
    refine ⟨mf,⟨u,add,by rw [map_at mf at0];exact pow⟩,?_⟩
    intro i mi
    obtain ⟨_,_,_,rfl,a,t,read⟩ := h i mi
    rw [map_at mf a,map_at mf t]
    exact read
  rintro ⟨_,⟨u,add,pow⟩,all⟩
  exact ⟨⟨u,_,add,pow,(mf.2 _ V.laws.infinity.1.1).2⟩,fun _ m =>
    ⟨_,_,_,rfl,(mf.2 _ m).2,(mf.2 _ (V.laws.infinity.1.2 _ m)).2,all _ m⟩⟩

theorem internal_tree_scale (V : ZFCModel.{0}) : ∃ Φ N, Scale V.toSets Φ N := by
  obtain ⟨S,hS⟩ := V.map_space V.omega V.omega
  obtain ⟨r,hr⟩ := V.relate V.omega S (push V.omega (V.env V.empty))
    (fun s => RowGraph V (s 0) (s 1) (s 2) (s 3)) (dRowGraph V 0 1 5 6)
  obtain ⟨Φ,mΦ,hΦ⟩ := select hr (by
    intro k mk
    obtain ⟨f,mf⟩ := scale_row mk
    exact ⟨_,(hS _).mpr mf.1,(row_graph mf.1).mpr mf⟩)
  have rows (k) (mk : V.mem k V.omega) : RowScale V k (V.app Φ k) :=
    (row_graph ((hS _).mp (mΦ.2 _ mk).1)).mp (hΦ _ mk)
  obtain ⟨s,hs⟩ := V.relate V.omega V.omega (V.env Φ)
    (fun z => ∃ f i x, V.atPair (z 2) (z 0) f ∧ i = V.succ (z 0) ∧ V.atPair f i x ∧
      BinaryBounds V x (z 1)) (by
        repeat' first | apply bounds_code | apply D.both | apply D.some |
          apply D.succEq | apply D.atPair)
  obtain ⟨N,mN,hN⟩ := select hs (by
    intro k mk
    have row := rows _ mk
    have m := row.1.2 _ (V.laws.infinity.1.2 _ mk)
    obtain ⟨y,my,br⟩ := power_bracket (α:=⟨_,m.1⟩) (ProductSpace.N.pos.mpr (row.2.2 _ mk).2)
    exact ⟨_,my,_,_,_,(mΦ.2 _ mk).2,rfl,m.2,br⟩)
  refine ⟨Φ,N,⟨_,mΦ⟩,mN,?_⟩
  intro k mk
  have row := rows _ mk
  refine ⟨row.1,row.2.1,fun _ m => (row.2.2 _ m).1,?_⟩
  obtain ⟨f,l,x,g,li,v,h⟩ := hN _ mk
  change V.atPair Φ k f at g
  change l = V.succ k at li
  subst l
  rw [← map_at mΦ g] at v
  rw [map_at row.1 v]
  exact h

theorem initial_stage (V : ZFCModel.{0}) [Countable V.obj] (d : Measured.Kind) :
    ∃ s : Forcing.Stage V.toSets, s.forcing = trivialOrder V ∧
      (∀ st : V.obj → Forcing.Stage V.toSets,
        (∀ p, s.forcing.valid p ↔ Forcing.Condition st V.empty p) ∧
        (∀ p q, s.forcing.valid p → s.forcing.valid q →
          (s.forcing.below p q ↔ Forcing.Extension st V.empty p q))) ∧
      StageMeaning V.toSets s d := by
  obtain ⟨G,g,_⟩ := generate (trivialOrder V) (p:=V.empty) rfl
  obtain ⟨Φ,N,sc⟩ := internal_tree_scale (extension (trivialCode V) g)
  obtain ⟨s,h₁,h₂,_,_,sem⟩ := stage_zero g d Φ N
  exact ⟨s,h₁,h₂,sem sc⟩

end
end IU11121.Spectra.FreshRows
