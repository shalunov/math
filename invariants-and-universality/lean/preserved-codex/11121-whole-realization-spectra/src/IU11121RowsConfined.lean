import IU11121RowsClub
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


variable (R : RandomOver V W V.omegaTwo) {f' : W.obj}

theorem confined_recipe (fd : WideClosure W f' (R.old d))
    (ok : Permitted V V.omega j d E u) (mu : V.Map u V.omega R.bits) :
    ∃ a, V.mem a d ∧ W.mem (W.app f' (R.old a)) (R.old d) ∧ Permitted V V.omega j a E u := by
  obtain ⟨r,hr⟩ := V.relate V.omega d (V.env u) (fun s =>
    ∃ y t, V.atPair (s 2) (s 0) y ∧ y = V.ordered (s 1) t) (by sets16410)
  obtain ⟨p,mp,ev⟩ := select hr (by
    intro n mn
    obtain ⟨a,b,ma,_,eq⟩ := (ok n _ mn (mu.2 _ mn).2).2
    exact ⟨a,ma,_,b,(mu.2 _ mn).2,eq⟩)
  have lift := (lift_map R mp).1
  rw [lift_omega] at lift
  obtain ⟨z,mz,bd,sub⟩ := fd.2 _ lift
  obtain ⟨a,ma,rfl⟩ := (R.membership _ _).mp mz
  refine ⟨a,ma,bd,?_⟩
  intro n y mn ey
  obtain ⟨perm,b,t,_,mt,eq⟩ := ok _ _ mn ey
  have le := sub _ (show W.mem (R.old n) W.omega by rw [← lift_omega R,lift_mem];exact mn)
  rw [(lift_map R mp).2 _ mn,lift_mem] at le
  obtain ⟨v,w,he,hv⟩ := ev _ mn
  have e : V.app p n = b := (ordered_inj (M := V) (hv.symm.trans
    (((map_at mu he).symm.trans (map_at mu ey)).trans eq))).1
  exact ⟨perm,b,t,e ▸ le,mt,eq⟩

theorem confine (gch : V.GCH) (one : R.old V.omegaOne = W.omegaOne)
    (two : R.old V.omegaTwo = W.omegaTwo)
    (sm : V.AtMost B V.omega) (j : V.obj) (x l U s F L H : W.obj)
    (ok : ∀ a b, V.mem b V.omegaTwo → Recipes V j R.bits B b a →
      ∃ y, W.mem y (R.old V.omegaTwo) ∧
        Reject W W.empty W.one W.omega x l U s F L H (R.old a) y) :
    ∃ d, V.mem d V.omegaTwo ∧ V.mem V.omega d ∧
      ∀ a, Recipes V j R.bits B d a →
        ∃ y, W.mem y (R.old d) ∧ Reject W W.empty W.one W.omega x l U s F L H (R.old a) y := by
  obtain ⟨C,D,mc,ev⟩ := recipe_family V j R.bits B V.omegaTwo
  have cw := next_inf (V := W) ⟨W.omega_card,.inl rfl⟩ W.laws.omegaOne_spec
  have nw : W.Next W.omegaOne (R.old V.omegaTwo) := two.symm ▸ W.laws.omegaTwo_spec
  have small (z) (mz : W.mem z (R.old V.omegaTwo)) :
      W.AtMost (W.app (R.old C) z) W.omegaOne := by
    obtain ⟨n,mn,rfl⟩ := (R.membership _ _).mp mz
    rw [(lift_map R mc).2 _ mn,← one]
    exact old_le R (recipe_bound gch sm mn (fun _ m => (ev _ mn _).mp m))
  obtain ⟨f,mf,read⟩ := simultaneous_exclusions (x := x) (l := l) (U := U)
    (s := s) (F := F) (L := L) (H := H) cw nw (lift_map R mc).1 small (by
      intro z mz p mp
      obtain ⟨n,mn,rfl⟩ := (R.membership _ _).mp mz
      rw [(lift_map R mc).2 _ mn] at mp
      obtain ⟨a,ma,rfl⟩ := (R.membership _ _).mp mp
      exact ok _ _ mn ((ev _ mn _).mp ma))
  have m' := mf
  rw [two] at m'
  obtain ⟨z,mz,wide⟩ := wide_closure m'
  obtain ⟨d,md,rfl⟩ := (R.membership V.omegaTwo _).mp (two.symm ▸ mz)
  have low := wide.1
  rw [← lift_omega R,lift_mem] at low
  refine ⟨d,md,low,?_⟩
  rintro a ⟨A,E,u,sp,mA,mE,mu,perm⟩
  obtain ⟨b,mb,bd,ok⟩ := confined_recipe R wide perm mu
  have mk := V.laws.omegaTwo_spec.1.1.1 _ md _ mb
  obtain ⟨y,my,ex⟩ := read _ ((lift_mem R _ _).mpr mk) (R.old a) (by
    rw [(lift_map R mc).2 _ mk,lift_mem]
    exact (ev _ mk _).mpr ⟨A,E,u,sp,mA,mE,mu,ok⟩)
  have od := ord_mem W.laws.omegaTwo_spec.1.1 mz
  exact ⟨y,od.1 _ bd _ my,ex⟩

end
end IU11121.Spectra.FreshRows
