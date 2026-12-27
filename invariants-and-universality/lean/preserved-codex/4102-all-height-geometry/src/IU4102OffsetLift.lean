import IU4102OffsetHistory
import IU4102UniformCodeLift
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def OffsetLift (w L A u T r b D k y : V) : Prop :=
  ∃ c m f x, tail u r c ∧ val T r m ∧ val m D f ∧ val f k x ∧ LiftOutput w L A c x b y

def offsetLiftF (w L A u T r b D k y : Nat) : F :=
  ex <| ex <| ex <| ex <| both (tailF (u+4) (r+4) 3) <| both (valF (T+4) (r+4) 2) <|
    both (valF 2 (D+4) 1) <| both (valF 1 (k+4) 0) (liftOutputF (w+4) (L+4) (A+4) 3 0 (b+4) (y+4))

theorem offsetLiftS (s : Nat → V) (w L A u T r b D k y : Nat) :
    sat (offsetLiftF w L A u T r b D k y) s ↔
      OffsetLift (s w) (s L) (s A) (s u) (s T) (s r) (s b) (s D) (s k) (s y) := by
  simp only [offsetLiftF,OffsetLift,exS,andS,tailS,valS,liftOutputS,push]

theorem FixedBank.offsetLift (H : ZF V)
    {w a L W C E Q P A G K M X B Z u i T r c b D k : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (hist : OffsetHistory w Z C B E u i T) (ri : r ∈ i)
    (tc : tail u r c) (cb : le c b) (ba : le b a) (dz : D ∈ Z) (kw : k ∈ w) :
    ∃ x, row C b x ∧ ∀ y, OffsetLift w L A u T r b D k y ↔ y = x := by
  obtain ⟨m,rm⟩ := total hist.1 ri
  have gm := (hist.read H rm tc).1
  obtain ⟨f,df⟩ := total gm dz
  obtain ⟨x,kx⟩ := total (typed gm df).2 kw
  obtain ⟨y,ey⟩ := liftOutputUnique (b := c) (x := x) H hw ha lad h.defaults ba
  have cy := (typed (typed gm df).2 kx).2
  have ly := (ey y).mpr rfl
  refine ⟨y,(liftOutputCorrect H hw ha lad tw h.defaults h.codes cb ba cy cy ly ly).1,
    fun z => ⟨?_,fun e => ⟨c,m,f,x,tc,rm,df,kx,(ey z).mpr e⟩⟩⟩
  rintro ⟨c',m',f',x',tc',rm',df',kx',l⟩
  have e := tailUnique H tc' tc
  have e' := unique hist.1 rm' rm
  subst c'; subst m'
  have e₁ := unique gm df' df
  subst f'
  exact (ey z).mp ((unique (typed gm df).2 kx' kx) ▸ l)

theorem FixedBank.offsetLiftKernel (H : ZF V)
    {w a L W C E Q P A G K M X B Z u i T r c b D U J J' f g k l x y p q : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (hist : OffsetHistory w Z C B E u i T)
    (tc : tail u r c) (cb : le c b) (ba : le b a)
    (dj : val B D J) (uj : val B U J') (jf : val J r f) (jg : val J' r g)
    (kx : val f k x) (ly : val g l y)
    (kp : OffsetLift w L A u T r b D k p) (lq : OffsetLift w L A u T r b U l q) :
    rel E r x y ↔ rel E b p q := by
  obtain ⟨c₁,m,F₀,x',t₁,rm,dm,kx',p'⟩ := kp
  obtain ⟨c₂,n,F₁,y',t₂,rn,un,ly',q'⟩ := lq
  have e₁ := tailUnique H t₁ tc
  have e₂ := tailUnique H t₂ tc
  have e₃ := unique hist.1 rn rm
  subst c₁; subst c₂; subst n
  obtain ⟨gm,em⟩ := hist.read H rm tc
  have ker := em D U J J' f g F₀ F₁ k l x y x' y' dj uj jf jg dm un kx ly kx' ly'
  exact ker.trans (liftOutputCorrect H hw ha lad tw h.defaults h.codes cb ba
    (typed (typed gm dm).2 kx').2 (typed (typed gm un).2 ly').2 p' q').2.2.symm

end IU4102.Native
