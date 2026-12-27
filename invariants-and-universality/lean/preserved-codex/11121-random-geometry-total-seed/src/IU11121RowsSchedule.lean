import IU11121RowsSmallImage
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


theorem dExcluded (V : ZFCModel.{0}) (F f u G H : Nat) :
    V.D (fun z => Excluded V (z F) (z f) (z u) (z G) (z H)) := by
  unfold Excluded Window Probe
  repeat' first | apply D.neg | apply D.imp | apply D.both | apply D.every | apply D.some |
    apply D.iff | apply D.atom | apply D.atPair | apply liftatPair | apply liftatom |
    apply lifteq | apply tOrdered | apply tOmega | apply tEmpty | apply tIndex

def Bank (V : ZFCModel.{0}) (S c ν h a p f A B C F u T : V.obj) :=
  ∀ w, V.mem w V.omega → ∃ G H, Bounded V G f A B C ∧ V.sub G p ∧
    ThinImage V S c ν h a w G ∧ Excluded V F f u G H ∧
    ∀ n, V.mem n V.omega → (V.atPair T w n ↔ V.mem n H)

theorem build_bank (pr : Probability V.toSets S c ν)
    (meas : Meas V.toSets S c p d h) (sq : ProdSet V.toSets V.omega V.omega Q)
    (cube : ProdSet V.toSets V.omega Q U) (mf : V.Map f V.omega Q)
    (onto : V.Onto f V.omega Q) (ev : Evaluation V i b μ p d ρ A B C r)
    (pg : Program V i Q U A B C) (ma : V.mem a c) (zero : V.app ν a = V.empty) (F u : V.obj) :
    ∃ T, V.sub T Q ∧ Bank V S c ν h a p f A B C F u T := by
  obtain ⟨R,hR⟩ := V.relate V.omega (V.power V.omega)
    (push S (push c (push ν (push h (push a (push p (push f (push A (push B (push C (push F (V.env u))))))))))))
    (fun z => ∃ G, Bounded V G (z 8) (z 9) (z 10) (z 11) ∧ V.sub G (z 7) ∧
      ThinImage V (z 2) (z 3) (z 4) (z 5) (z 6) (z 0) G ∧
      Excluded V (z 12) (z 8) (z 13) G (z 1))
    (by
      apply D.some
      exact (dUniformBound V 0 12 13 14 15).both ((D.sub V 0 11).both
        ((dImage V 6 7 8 9 10 1 0).both (dExcluded V 16 12 17 0 2))))
  obtain ⟨L,mL,read⟩ := select hR (by
    intro w mw
    obtain ⟨G,sub,bd,img⟩ := thin_image pr meas sq cube mf onto ev pg ma zero mw
    obtain ⟨H,ex⟩ := mark V F f u G
    exact ⟨H,(V.laws.power_spec _ _).mpr (fun _ m => ((ex _).mp m).1),G,bd,sub,img,ex⟩)
  obtain ⟨T,hT⟩ := V.cut Q (V.env L)
    (fun z => ∃ w n H, z 0 = V.ordered w n ∧ V.atPair (z 1) w H ∧ V.mem n H) (by sets16410)
  refine ⟨T,fun _ m => ((hT _).mp m).1,?_⟩
  intro w mw
  obtain ⟨G,bd,sub,img,ex⟩ := read _ mw
  refine ⟨G,V.app L w,bd,sub,img,ex,?_⟩
  intro n mn
  unfold Sets.atPair
  rw [hT,and_iff_right ((prod_mem sq).mpr ⟨mw,mn⟩)]
  constructor
  · rintro ⟨x,y,H,eq,e,m⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    change V.atPair L _ H at e
    rw [map_at mL e]
    exact m
  exact fun m => ⟨w,n,_,rfl,(mL.2 _ mw).2,m⟩

end
end IU11121.Spectra.FreshRows
