import IU11121RowsFormulaLift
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


variable (R : RandomOver V W k)
theorem bit_name (codes : CodeSupport R) (y₁ : W.obj) :
    ∃ g, V.Map g V.omega R.events ∧ ∀ n, V.mem n V.omega →
      (W.mem (R.old (V.app g n)) R.G ↔ W.atPair y₁ (R.old n) W.one) := by
  obtain ⟨t,ht⟩ := W.cut (R.old V.omega) (push y₁ (W.env W.one))
    (fun a => W.atPair (a 1) (a 0) (a 2)) (by sets16410)
  obtain ⟨_,_,_,_,q,u,mq,oq,mu,ev⟩ := codes _ (V.refl_bound _) ⟨_,V.laws.infinity.1.1⟩ _
    (show W.sub t (R.old V.omega) from fun _ m => ((ht _).mp m).1)
  obtain ⟨r,hr⟩ := V.relate V.omega R.events (push q (push u (V.env V.omega)))
    (fun a => ∃ i, V.mem i (a 4) ∧ V.atPair (a 2) i (a 0) ∧ V.atPair (a 3) i (a 1)) (by sets16410)
  obtain ⟨g,mg,send⟩ := select hr (by
    intro n mn
    obtain ⟨i,mi,rfl⟩ := oq _ mn
    exact ⟨_,(mu.2 _ mi).1,i,mi,(mq.2 _ mi).2,(mu.2 _ mi).2⟩)
  refine ⟨g,mg,?_⟩
  intro n mn
  obtain ⟨i,mi,en,eg⟩ := send _ mn
  change V.atPair q i n at en
  change V.atPair u i (V.app g n) at eg
  have eq := (ev _ mi).2.symm
  rw [map_at mq en,map_at mu eg,ht,and_iff_right ((lift_mem R _ _).mpr mn)] at eq
  exact eq

theorem register_path (P : Data V R.bits R.space R.events c f R.ν)
    (codes : CodeSupport R) {U' : W.obj} (arr : ArrayBit R U') (li : Lists V L)
    (xt : Triples V X) (kl : V.Product L L K) (prod : V.Product X K B)
    (y₁ : W.obj) :
    ∃ s h A, V.sub s R.bits ∧ V.Map h s V.omega ∧ V.InjOn h s ∧ V.mem A (V.power B) ∧
      ∀ bit : W.obj → Prop,
      (∀ i, V.mem i s → (bit (R.old (V.app h i)) ↔ W.app U' (R.old i) = R.old V.one)) →
        ∀ n, W.mem n W.omega → (W.atPair y₁ n W.one ↔ FormulaPass W (R.old L) (R.old A) n bit) := by
  obtain ⟨g,mg,ev⟩ := bit_name R codes y₁
  obtain ⟨s,h,A,ss,mh,ih,mA,read⟩ := register_events R P arr li xt kl prod mg
  refine ⟨s,h,A,ss,mh,ih,mA,?_⟩
  intro bit ok n mn
  obtain ⟨j,mj,rfl⟩ := (R.membership V.omega n).mp ((lift_omega R).symm ▸ mn)
  exact (ev _ mj).symm.trans ((read (fun i => bit (R.old i)) ok _ mj).trans (lifted_formula R L A j bit).symm)

end
end IU11121.Spectra.FreshRows
