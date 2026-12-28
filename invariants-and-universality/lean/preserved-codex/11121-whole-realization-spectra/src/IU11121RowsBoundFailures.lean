import IU11121RowsTrialFirst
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

variable {b' c' g' : V.obj}

theorem MatchesTape.agree (mt : MatchesTape V p T s w)
    (nd : Node V.toSets κ N s k) (cut : TapeCut V κ N K l) (kl : V.sub k l)
    (sub : V.sub K J) (mw : V.Map w J V.two) (mx : V.Map x J V.two)
    (eq : ∀ i, V.mem i K → V.app w i = V.app x i) : MatchesTape V p T s x := by
  obtain ⟨_,ms⟩ := nd.2.1
  intro t i n g P y a b c sy j z yz d
  have mi := (pair_domain ms sy).1
  have my := nd.2.2 _ mi
  rw [map_at ms sy] at my
  have m := cut i j (kl _ mi) (pair_domain my yz).1
  have e := (eq _ m).symm.trans (map_at mw (mt _ _ _ _ _ _ a b c sy j z yz d))
  exact e ▸ (mx.2 _ (sub _ m)).2

theorem long_matches (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tr : InternalTree.Tree V.toSets κ Φ N p T r) (sq : V.Product V.omega V.omega J)
    (law : Data V J Z b c g μ) (cl : ProductClosed V Z c S)
    (high : ∀ i, V.mem i V.omega → ∃ w, V.mem w S ∧ ∃ j, V.mem j V.omega ∧
      V.sub i j ∧ TapeEnd V κ N p T j w) :
    ∃ w, V.mem w S ∧ LiveTape V κ N p T w := by
  obtain ⟨R,rr⟩ := V.relate V.omega Z (push S (push N (push p (V.env T))))
    (fun z => V.mem (z 1) (z 2) ∧ ∃ j, V.mem j V.omega ∧ V.sub (z 0) j ∧
      TapeEnd V κ (z 3) (z 4) (z 5) j (z 1))
    (by repeat' first | apply tapeEndD std | apply D.sub | apply D.atom | apply D.both |
          apply D.some | apply liftatom | apply tIndex | apply tOmega)
  change V.Rel V.omega Z R (fun i w => V.mem w S ∧ ∃ j, V.mem j V.omega ∧ V.sub i j ∧
    TapeEnd V κ N p T j w) at rr
  obtain ⟨G,pf,cof⟩ := cofinal_ultra rr (by
    intro n mn
    obtain ⟨w,mw,eq⟩ := high _ mn
    exact ⟨w,((cl.adhesion law _).mp mw).1,mw,eq⟩)
  obtain ⟨w,mw,sel⟩ := point law.alg.1 pf
  refine ⟨w,(cl.adhesion law _).mpr ⟨mw,?_⟩,?_⟩
  · intro K fin
    obtain ⟨D,md,agree⟩ := finite_test law.alg.1 pf.1 mw sel fin
    obtain ⟨_,t,_,_,_,⟨mt,_⟩,td⟩ := cof _ md _ V.laws.infinity.1.1
    exact ⟨t,mt,agree _ td⟩
  intro s k ms nd hit
  have mk := V.laws.infinity.1.2 _ nd.1
  obtain ⟨K,fk,_,cut⟩ := tape_cut sc sq κ ⟨_,mk⟩ (finite_zero V J)
  obtain ⟨D,md,agree⟩ := finite_test law.alg.1 pf.1 mw sel fk
  obtain ⟨i,t,_,si,mt,⟨_,j,mj,ij,last⟩,td⟩ := cof _ md _ mk
  have wm := (law.alg.1 _).mp mw
  have tm := (law.alg.1 _).mp mt
  have ft := hit.agree nd cut (fun _ m => (V.mem_succ _ _).mpr (.inl m)) fk.1 wm tm
    (fun _ m => (agree _ td _ m).symm)
  obtain ⟨v,cv,hv⟩ := last.next std sc tr mj tm ms nd ft
    (ij _ (si _ ((V.mem_succ _ _).mpr (.inr rfl))))
  exact ⟨v,cv,hv.agree cv.2.1 cut (fun _ m => m) fk.1 tm wm (agree _ td)⟩

end
end IU11121.Spectra.FreshRows
