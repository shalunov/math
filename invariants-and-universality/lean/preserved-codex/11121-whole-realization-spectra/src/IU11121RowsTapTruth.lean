import IU11121RowsRoute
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


variable (R : RandomOver V W k) {U' X' Y' : W.obj}

theorem actual_tap (sq : ProdSet V.toSets V.two V.omega j) (arr : ArrayBit R U')
    (mx : AxisStream R U' q V.empty X') (my : AxisStream R U' q V.one Y')
    (ma : V.mem a R.bits) (mn : V.mem n V.omega) (mu : V.Map u V.omega R.bits)
    (route : (¬ V.mem n E ∧ V.app u n = a) ∨
      (V.mem n E ∧ V.mem (V.app u n) j ∧ V.app q (V.app u n) = a)) :
    Tap W W.empty W.one U' (R.old u) (R.old E) X' Y' (R.old n) ↔ W.app U' (R.old a) = R.old V.one := by
  have mw := (lift_map R mu).1
  rw [lift_omega] at mw
  have nw : W.mem (R.old n) W.omega := (lift_omega R) ▸ (lift_mem R _ _).mpr mn
  rcases route with ⟨ne,eq⟩|⟨m,jm,eq⟩
  · rw [tap_direct mw nw (fun h => ne ((lift_mem R _ _).mp h)),(lift_map R mu).2 _ mn,eq,carry_one]
    exact (binary_value arr.1 ((lift_mem R _ _).mpr ma)).symm
  obtain ⟨v,t,mv,mt,e⟩ := (sq _).mp jm
  have ax : W.app (R.old u) (R.old n) = W.ordered (R.old v) (R.old t) := by
    rw [(lift_map R mu).2 _ mn,e,lift_ordered]
  have tw : W.mem (R.old t) W.omega := (lift_omega R) ▸ (lift_mem R _ _).mpr mt
  rw [tap_axis mw nw ((lift_mem R _ _).mpr m) ax,← binary_value mx.1.1 tw,← binary_value my.1.1 tw,
    mx.2 _ mt,my.2 _ mt,carry_one]
  rw [e] at eq
  rcases (two_iff V.laws _).mp mv with rfl|rfl
  · rw [lift_empty,eq,and_iff_right rfl,or_iff_left (fun h => (one_ne W.laws).symm h.1)]
  rw [carry_one,eq,and_iff_right rfl,or_iff_right (fun h => one_ne W.laws h.1)]

theorem route_path {Z' : W.obj} (P : Data V R.bits R.space R.events c f R.ν)
    (codes : CodeSupport R) (arr : ArrayBit R U') (li : Lists V L)
    (xt : Triples V X) (kl : V.Product L L K) (prod : V.Product X K B)
    (sq : ProdSet V.toSets V.two V.omega j) (mh : V.Map h j R.bits)
    (ih : V.InjOn h j) (off : OffRows V j h d) (dk : V.sub d k)
    (low : V.mem V.omega d) (od : V.Ordinal d) :
    ∃ A E u q, V.mem A (V.power B) ∧ V.mem E (V.power V.omega) ∧
      V.Map u V.omega R.bits ∧ Permitted V V.omega j d E u ∧
      V.Map q j R.bits ∧ V.InjOn q j ∧ OffRows V j q d ∧
      (∀ n, V.mem n V.omega → V.app q (V.ordered V.empty n) = V.app h (V.ordered V.empty n)) ∧
      ∀ X' Y', AxisStream R U' q V.empty X' → AxisStream R U' q V.one Y' →
        ∀ n, W.mem n W.omega → (W.atPair Z' n W.one ↔
          FormulaPass W (R.old L) (R.old A) n
            (Tap W W.empty W.one U' (R.old u) (R.old E) X' Y')) := by
  obtain ⟨s,w,A,ss,mw,iw,mA,read⟩ := register_path R P codes arr li xt kl prod Z'
  obtain ⟨q,mq,iq,fresh,fixed,cover⟩ := wire_second sq mh ih off ss ⟨w,mw,iw⟩
  obtain ⟨E,u,mE,mu,ok,route⟩ := route_inputs R.product.1 sq dk low od ss mw iw mq cover
  exact ⟨A,E,u,q,mA,mE,mu,ok,mq,iq,fresh,fixed,fun _ _ mx my =>
    read _ (fun a ma => actual_tap R sq arr mx my (ss _ ma) (mw.2 _ ma).1 mu (route a ma))⟩

end
end IU11121.Spectra.FreshRows
