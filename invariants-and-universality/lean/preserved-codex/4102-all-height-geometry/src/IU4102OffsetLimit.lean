import IU4102OffsetPathKernel
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def OffsetLimit (w L W A u i T d z c : V) : Prop :=
  ∃ F₀, OffsetRoute w L u i d z F₀ ∧ OffsetPaths w L W A u i T d F₀ c

def offsetLimitF (w L W A u i T d z c : Nat) : F :=
  ex <| both (offsetRouteF (w+1) (L+1) (u+1) (i+1) (d+1) (z+1) 0)
    (offsetPathsF (w+1) (L+1) (W+1) (A+1) (u+1) (i+1) (T+1) (d+1) 0 (c+1))

theorem offsetLimitS (s : Nat → V) (w L W A u i T d z c : Nat) :
    sat (offsetLimitF w L W A u i T d z c) s ↔
      OffsetLimit (s w) (s L) (s W) (s A) (s u) (s i) (s T) (s d) (s z) (s c) := by
  simp only [offsetLimitF,OffsetLimit,exS,andS,offsetRouteS,offsetPathsS,push]

theorem FixedBank.translateLimit (H : ZF V)
    {w a L W C E Q P A G K M X B Z u i T d z : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (hist : OffsetHistory w Z C B E u i T) (zx : sub Z X)
    (ia : i ∈ a) (ui : u ∈ i) (td : tail u i d) (ld : lim d) (zw : z ∈ w) :
    ∃ c, SlotMap w Z C d c ∧ Aligned B E i d c ∧
      ∀ c', SlotMap w Z C d c' → (OffsetLimit w L W A u i T d z c' ↔ c' = c) := by
  have oi := ordMember ha ia
  have li := offsetLimit H oi ui td ld
  have da : d ∈ a := (lengthLe H oi td).elim (ha.1 i ia d) (fun e => e.symm ▸ ia)
  obtain ⟨F₀,ef,route⟩ := actualOffsetRoute H hw ha lad tw ia ui td ld
    (h.layout.omegaSlots i ia li) (h.layout.omegaSlots d da ld) zw
  obtain ⟨c,gc,ec⟩ := codedBank (Z := Z) (w := w) (T := row C d) H
    (OffsetPath w L W A u i T d F₀) (offsetPathF 3 4 5 6 7 8 9 10 11 2 1 0)
    (push w (push L (push W (push A (push u (push i (push T (push d fun _ => F₀))))))))
    (by intros; simp only [offsetPathS,push])
    (fun _ _ => h.makeOffsetPath H hw ha lad tw hist zx ia li da ld route)
  refine ⟨c,gc,?_,fun c' gc' => ⟨?_,fun e => ⟨F₀,ef,e.symm ▸ ec⟩⟩⟩
  · intro D U J J' f g r s k l x y p q dj uj jf jg dr us kx ly kp lq
    exact h.offsetPathKernel H hw ha lad tw hist ia li da ld route dj uj jf jg kx ly
      (typed (typed gc dr).2 kp).2 (typed (typed gc us).2 lq).2
      (ec D r k p dr kp) (ec U s l q us lq)
  · rintro ⟨F₁,ef',ec'⟩
    have e := ef'.uniqueRoute H hw lad ef
    subst F₁
    apply sameSlots H gc' gc
    intro D f g k x y df dg kx ky
    have hx := ec' D f k x df kx
    have hy := ec D g k y dg ky
    exact graphValUnique H hx.1 hy.1 fun l v => (hx.2 l v).trans (hy.2 l v).symm

end IU4102.Native
