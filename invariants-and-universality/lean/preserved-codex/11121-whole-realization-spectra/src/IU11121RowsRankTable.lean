import IU11121RowsRankSeparate
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def Tables (V : ZFCModel.{0}) (c h K : V.obj) :=
  V.Map h V.omegaOne (V.power K) ∧
    ∀ a, V.mem a V.omegaOne → V.Map (V.app h a) V.omega c

theorem choose_table 
    (Kp : V.Product V.omega c K)
    (s : Nat → V.obj) (P : (Nat → V.obj) → V.obj → V.obj → V.obj → Prop)
    (dr : ∀ (idx : Nat → Nat) (a n t : Nat), V.D (fun z =>
      P (fun i => z (idx i)) (z a) (z n) (z t)))
    (ex : ∀ a n, V.mem a V.omegaOne → V.mem n V.omega → ∃ t, V.mem t c ∧ P s a n t) :
    ∃ h, Tables V c h K ∧ ∀ a n, V.mem a V.omegaOne → V.mem n V.omega →
      P s a n (V.app (V.app h a) n) := by
  obtain ⟨r,hr⟩ := V.relate V.omegaOne (V.power K) (push V.omega (push c s))
    (fun z => V.Map (z 1) (z 2) (z 3) ∧ ∀ n t, V.atPair (z 1) n t →
      P (fun i => z (i+4)) (z 0) n t) (by
        apply D.both
        · exact D.graph V 1 5 6
        apply D.every; apply D.every; apply D.imp
        · exact D.atPair V 3 1 0
        exact dr (fun i => i+9) 2 1 0)
  have choose (a) (ma : V.mem a V.omegaOne) : ∃ g, V.Map g V.omega c ∧
      ∀ n t, V.atPair g n t → P s a n t := by
    obtain ⟨p,hp⟩ := V.relate V.omega c (push a s)
      (fun z => P (fun i => z (i+3)) (z 2) (z 0) (z 1)) (by
        exact dr (fun i => i+6) 5 0 1)
    obtain ⟨g,mg,ev⟩ := select hp (by
      intro n mn
      obtain ⟨t,mt,h⟩ := ex a n ma mn
      exact ⟨_,mt,h⟩)
    refine ⟨_,mg,?_⟩
    intro n t m
    rw [← map_at mg m]
    exact (ev n (pair_domain mg m).1)
  obtain ⟨h,mh,ev⟩ := select hr (by
    intro a ma
    obtain ⟨g,mg,read⟩ := choose _ ma
    refine ⟨g,(V.laws.power_spec _ _).mpr ?_,mg,fun n t h => (read _ _ h)⟩
    intro z mz
    obtain ⟨n,mn,e⟩ := mg.1 _ mz
    exact (Kp _).mpr ⟨_,_,mn,(mg.2 _ mn).1,e⟩)
  exact ⟨h,⟨mh,fun _ m => (ev _ m).1⟩,fun a n ma mn =>
    ((ev _ ma).2 _ _ (((ev _ ma).1.2 _ mn).2))⟩

end
end IU11121.Spectra.FreshRows
