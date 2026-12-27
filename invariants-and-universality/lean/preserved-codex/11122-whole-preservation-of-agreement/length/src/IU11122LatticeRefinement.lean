import IU11122LatticeGrammar

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

/-- A cell of mesh 1/K cannot span distinct rational tests with
denominators D and G once K exceeds their product. -/
theorem tick_separation (hd : 0 < D) (hg : 0 < G)
    (a : Tick A B D p) (b : Tick E F G q) (lt : LessQ V p q)
    (mesh : D*G < K) (tl : Tick I₀ J₀ K l) (tr : Tick (I₀+1) J₀ K r)
    (low : ¬ LessQ V p l) (high : ¬ LessQ V r q) : False := by
  have hk := (N.nonneg _).trans_lt mesh
  have lo := le_of_not_gt (mt (tick_lt hd hk a tl).mpr low)
  have hi := le_of_not_gt (mt (tick_lt hk hg tr b).mpr high)
  have h := add_le_add (mul_le_mul_of_nonneg_right lo hg.le) (mul_le_mul_of_nonneg_right hi hd.le)
  have cross := step_le.mpr ((tick_lt hd hg a b).mp lt)
  have bad : (E*D+B*G)*K ≤ (A*G+F*D)*K+D*G := by
    apply le_of_add_le_add_left (a := (I₀+J₀)*D*G)
    calc
      _ = (I₀*D+B*K)*G+(E*K+J₀*G)*D := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have lower := mul_le_mul_of_nonneg_right cross hk.le
  rw [add_mul,one_mul] at lower
  exact (plus_strict mesh _).not_ge (lower.trans bad)

def HalfHit (V : ZFCModel.{0}) (l r y : V.obj) := V.mem l y ∧ ¬ V.mem r y

theorem tick_margin (lt : LessQ V p q) :
    ∃ n : N V, ∀ a b d : N V, n < d → ∀ l r, Tick a b d l → Tick (a+1) b d r →
      ¬ LessQ V p l → ¬ LessQ V r q → False := by
  obtain ⟨sp,sq,_⟩ := lessQ_iff.mp lt
  obtain ⟨_,_,d,hd,tp⟩ := tick_of_signed sp
  obtain ⟨_,_,g,hg,tq⟩ := tick_of_signed sq
  exact ⟨d*g,fun _ _ _ h _ _ tl tr => tick_separation hd hg tp tq lt h tl tr⟩

theorem box_refinement (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (op : OpenOnLine V S u) (hb : 0 < B)
    (sx : V.mem x S) (mx : V.mem x u) (band : BoxBand B x) (dy : Dyadic V d) :
    ∃ n a : N V, a < B*dy.width n+B*dy.width n ∧
      ∃ l r, BoxTick B (dy.width n) a l ∧ BoxTick B (dy.width n) (a+1) r ∧
        HalfHit V l r x ∧ ∀ y, V.mem y S → HalfHit V l r y → V.mem y u := by
  have cx := (hs _).mp sx
  obtain ⟨p,q,_,⟨px,s,sq,ns⟩,all⟩ := op _ sx mx
  obtain ⟨sp,p',px',lt⟩ := cx.2.2.1 _ px
  obtain ⟨s',ss',sq'⟩ := lessQ_between sq
  obtain ⟨i,low⟩ := tick_margin (lessQ_iff.mpr ⟨sp,(cx.2.2.1 _ px').1,lt⟩)
  obtain ⟨j,high⟩ := tick_margin ss'
  let n := i+j
  have hd := dy.pos n
  obtain ⟨a,sa,l,r,tl,tr,xl,xr⟩ := box_location cx hb hd band
  have sl := tick_signed hd tl
  have sr := tick_signed hd tr
  have pl : LessQ V p l := by
    by_contra no
    exact low _ _ _ ((le_add_of_nonneg_right (N.nonneg j)).trans_lt (dy.growth n))
      _ _ tl tr no (fun h => xr (cx.2.2.2 _ _ sr px' (lessQ_iff.mp h).2.2))
  have rs : LessQ V r s' := by
    by_contra no
    exact high _ _ _ ((le_add_of_nonneg_left (N.nonneg i)).trans_lt (dy.growth n))
      _ _ tl tr (fun h => ns (cx.2.2.2 _ _ (lessQ_iff.mp sq).1 xl (lessQ_iff.mp h).2.2)) no
  refine ⟨n,a,sa,l,r,tl,tr,⟨xl,xr⟩,?_⟩
  intro y sy hy
  have cy := (hs _).mp sy
  exact all y sy ⟨cy.2.2.2 _ _ sp hy.1 (lessQ_iff.mp pl).2.2,
    s',sq',fun h => hy.2 (cy.2.2.2 _ _ sr h (lessQ_iff.mp rs).2.2)⟩

end
end IU11122
