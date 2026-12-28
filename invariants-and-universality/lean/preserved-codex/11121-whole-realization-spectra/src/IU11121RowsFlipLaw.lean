import IU11121RowsFlip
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


theorem flip_cylinder (P : Data V j x b c f g) (mh : V.Map h x x)
    (flip : ∀ a, V.mem a x → Flips V s j a (V.app h a)) (bas : ProductSpace.Basic V j x a) :
    ∃ t, V.mem t b ∧ Pre V.toSets x h a t ∧ V.app g a = V.app g t := by
  obtain ⟨u,v,fin,mv,cy⟩ := bas
  obtain ⟨w,mw,turn⟩ := flip_on s mv
  obtain ⟨t,mt,ct,_⟩ := cylinder P.alg fin mw
  refine ⟨t,mt,?_,?_⟩
  · intro r
    rw [ct]
    refine and_congr_right fun m => ?_
    rw [cy,and_iff_right (mh.2 _ m).1]
    refine forall_congr' fun i => forall_congr' fun mi => ?_
    have hx := (P.alg.1 _).mp (mh.2 _ m).1
    have mx := (P.alg.1 _).mp m
    exact two_state (mx.2 _ (fin.1 _ mi)).1 (hx.2 _ (fin.1 _ mi)).1 (mv.2 _ mi).1
      (mw.2 _ mi).1 ((flip _ m _ (fin.1 _ mi)).trans (turn _ mi).symm)
  · obtain ⟨_,sp⟩ := V.map_space u V.two
    rw [P.same (cylinder_value P.alg.1 P.led fin mv cy sp).1,
      P.same (cylinder_value P.alg.1 P.led fin mw ct sp).1]
    exact uniform P.alg.1 P.led fin mv mw cy ct

theorem flip_law (P : Data V j x b c f g) (mh : V.Map h x x)
    (flip : ∀ a, V.mem a x → Flips V s j a (V.app h a)) :
    Meas V.toSets x b x b h ∧ IU11122.PushLaw V x b g b h g := by
  have obs := generated_read P.probability.1 P.alg.2 mh (by
    intro a ma
    obtain ⟨t,mt,pre,_⟩ := flip_cylinder P mh flip ma
    exact ⟨_,mt,pre⟩)
  obtain ⟨ν,pr,ev⟩ := IU11122.push_probability P.probability P.probability.1 obs
  obtain ⟨A,dyn,rd⟩ := agreement_family P.probability pr
  obtain ⟨L,hL⟩ := V.cut b (push j (push x (push V.omega (push V.two (V.env V.empty)))))
    (fun z => Raw V (z 1) (z 2) (z 3) (z 4) (z 0) ∨ z 0 = z 5)
    (by unfold Raw;sets16410)
  have read (e) : V.mem e L ↔ ProductSpace.Basic V j x e ∨ e = V.empty := by
    refine (hL _).trans ?_
    change V.mem e b ∧ (Raw V j x V.omega V.two e ∨ e = V.empty) ↔ _
    rw [raw_iff P.alg.1]
    exact and_iff_right_of_imp fun h => h.elim (P.alg.2.2.1 _)
      (fun eq => eq.symm ▸ sigma_empty P.probability.1)
  have pair : PairClosed V L L L := by
    intro a e t ma me cap
    apply (read _).mpr
    rcases (read _).mp ma with ha|rfl
    · rcases (read _).mp me with he|rfl
      · exact cylinders_intersect P.alg ha he cap
      exact .inr (empty_bound (V := V) fun _ m => ((cap _).mp m).2)
    exact .inr (empty_bound (V := V) fun _ m => ((cap _).mp m).1)
  have gen : Generated V.toSets x b (fun e => ProductSpace.Basic V j x e ∨ e = V.empty) :=
    ⟨P.probability.1,fun _ m => ((hL _).mp ((read _).mpr m)).1,
      fun d sig inc => P.alg.2.2.2 d sig fun _ m => inc _ (.inl m)⟩
  have sub : V.sub L A := by
    intro a ma
    have m := ((hL _).mp ma).1
    refine (rd _).mpr ⟨m,?_⟩
    rcases (read _).mp ma with bas|rfl
    · obtain ⟨u,mu,pre,eq⟩ := flip_cylinder P mh flip bas
      exact eq.trans (ev _ _ m mu pre).symm
    exact P.probability.2.2.2.1.trans pr.2.2.2.1.symm
  exact ⟨obs,fun a t ma mt pre =>
    ((rd _).mp (dynkin_generated gen read pair dyn sub a ma)).2.trans (ev a t ma mt pre)⟩

end
end IU11121.Spectra.FreshRows
