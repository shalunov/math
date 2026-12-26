import IU845LawLink
import IU844FiniteChoice
import IU844Fresh
namespace IU845.Join
universe u
variable {M : Type u} [L.Structure M]
variable {z w C c f g o Y q μ τ ρ n r p a b d x y v A B D' E' h i j k s t X F : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3500000
attribute [local instance] same
variable {β : Base M} {l m u' : Fr β}

def Column (a p x : M) := ∀ i j, At a i j → ∀ v, At x i v ↔ At p j v

theorem column (Z : ZF M) (ma : Plays w a) (mp : Plays w p) :
    ∃ x, Plays w x ∧ Column a p x := by
  obtain ⟨x,mx,comp⟩ := (maps.mp ma).compose (maps.mp mp) (sameZF Z)
  refine ⟨x,maps.mpr mx,?_⟩
  intro i j ij v
  obtain ⟨t,jt⟩ := Graph.get mp (Graph.pair ma ij).2
  exact ⟨fun iv => mx.1.unique (comp _ _ _ ij jt) iv ▸ jt,comp _ _ _ ij⟩

structure Clocks (w a b : M) : Prop where
  left : Plays w a
  right : Plays w b
  even : ∀ n i, At a n i → IU844.Even w i
  odd : ∀ n i, At b n i → ¬ IU844.Even w i
  fill : ∀ i, i ∈ₘ w → (∃ n, At a n i) ∨ ∃ n, At b n i
  ainj : InjectiveGraph a
  binj : InjectiveGraph b
  before : ∀ n i j k, At a n i → At b j k → j ∈ₘ n → k ∈ₘ i
  through : ∀ n i j k, At b n i → At a j k → (j ∈ₘ n ∨ j = n) → k ∈ₘ i

theorem clocks (Z : ZF M) (hw : Omega w) : ∃ a b, Clocks w a b := by
  have zf := sameZF Z
  obtain ⟨a,hd⟩ := zf.doubleRun hw
  let R (n k : M) := ∃ i, At a n i ∧ Succ i k
  have d : D (fun v : Fin 2 → M => R (v 0) (v 1)) := by unfold R Succ; by_formula
  obtain ⟨b,mb,e⟩ := Z.formGraph w R (fun i => i ∈ₘ w) d (by
    intro n nw
    obtain ⟨i,ni⟩ := hd.1.1.total nw
    obtain ⟨k,sk,_⟩ := hw.1.2 i (hd.1.2 n i nw ni)
    refine ⟨k,⟨i,ni,sk⟩,?_⟩
    rintro l ⟨j,nj,sj⟩
    obtain rfl := hd.1.1.unique ni nj
    exact Z.succEq sj sk) (by
      rintro n nw k ⟨i,ni,sk⟩
      exact zf.smem hw (hd.1.2 _ _ nw ni) sk)
  have odd {n k : M} (nk : At b n k) : R n k := (e n (mb.pair nk).1 k).mp nk
  refine ⟨a,b,maps.mpr hd.1,mb,fun _ _ h => hd.even zf hw h,?_,?_,
    hd.injective zf hw,?_,?_,?_⟩
  · intro n k nk
    obtain ⟨i,ni,sk⟩ := odd nk
    exact hd.odd zf hw ni sk
  · intro i iw
    rcases hd.parity zf hw iw with h|⟨n,j,nj,sj⟩
    · exact .inl h
    exact .inr ⟨n,(e n (hd.1.1.domain nj) i).mpr ⟨j,nj,sj⟩⟩
  · intro n m k nk mk
    obtain ⟨i,ni,sk⟩ := odd nk
    obtain ⟨j,mj,sj⟩ := odd mk
    obtain rfl := Z.succInj sk sj
    exact hd.injective zf hw _ _ _ ni mj
  · intro n i j k ni jk jn
    obtain ⟨l,jl,sk⟩ := odd jk
    exact (zf.succBelow hw (hd.1.2 _ _ (hd.1.1.domain ni) ni) sk
      (hd.strict zf hw jl ni jn)).resolve_right (fun eq =>
        hd.odd zf hw jl sk (eq.symm ▸ hd.even zf hw ni))
  · intro n i j k ni jk jn
    obtain ⟨l,nl,si⟩ := odd ni
    exact (si k).mpr (jn.imp (hd.strict zf hw jk nl) fun h => hd.1.1.unique (h ▸ jk) nl)

theorem Clocks.payoff (clock : Clocks w a b) (Z : ZF M)
    (typed : ∀ p, p ∈ₘ A → IU844.Maps p w w) :
    ∃ B, (∀ p, p ∈ₘ B → ∃ x y, Plays w x ∧ Plays w y ∧ OP x y p) ∧
      ∀ p x y, Plays w p → Plays w x → Plays w y → Column a p x → Column b p y →
        (At B x y ↔ p ∈ₘ A) := by
  obtain ⟨X,hx⟩ := Z.playSpace w
  let P (x y : M) := ∃ p, p ∈ₘ A ∧ Column a p x ∧ Column b p y
  have d : D (fun v : Fin 2 → M => P (v 0) (v 1)) := by unfold P Column; by_formula
  obtain ⟨B,hB,e⟩ := Z.relation X X P d
  refine ⟨B,?_,?_⟩
  · intro p pb
    obtain ⟨x,y,xx,yx,op⟩ := hB p pb
    exact ⟨x,y,(hx x).mp xx,(hx y).mp yx,op⟩
  intro p x y mp mx my cx cy
  refine (e _ _ ((hx x).mpr mx) ((hx y).mpr my)).trans ⟨?_,fun pa => ⟨p,pa,cx,cy⟩⟩
  rintro ⟨q,qa,qx,qy⟩
  suffices q = p from this ▸ qa
  apply Z.playEq (maps.mpr (typed q qa)) mp
  intro i iw v
  rcases clock.fill i iw with ⟨n,ni⟩|⟨n,ni⟩
  · exact (qx n i ni v).symm.trans (cx n i ni v)
  · exact (qy n i ni v).symm.trans (cy n i ni v)
end IU845.Join
