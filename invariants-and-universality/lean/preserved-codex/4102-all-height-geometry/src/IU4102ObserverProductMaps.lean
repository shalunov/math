import IU4102ObserverInterleave
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w z J T s h h' h'' d i j k n m q x y v r p l u b D A U X E R a C g f t B Y Z F₀ θ I o : V}

def Coupling (p q g h u v x y : V) : Prop :=
  ∃ i j b c, val p x i ∧ val q x j ∧ val g i b ∧ val h j c ∧ val u y b ∧ val v y c

def couplingF (p q g h u v x y : Nat) : F :=
  ex (ex (ex (ex (both (valF (p+4) (x+4) 3) (both (valF (q+4) (x+4) 2)
    (both (valF (g+4) 3 1) (both (valF (h+4) 2 0)
      (both (valF (u+4) (y+4) 1) (valF (v+4) (y+4) 0)))))))))

theorem couplingS (s : Nat → V) (p q g h u v x y : Nat) :
    sat (couplingF p q g h u v x y) s ↔
      Coupling (s p) (s q) (s g) (s h) (s u) (s v) (s x) (s y) := by
  simp only [couplingF,Coupling,exS,andS,valS,push]

theorem StreamProduct.openCoupling (H : ZF V) (hw : omega w)
    (a : StreamProduct w p q) (b : StreamProduct w u v)
    (og : OpenParam w g) (oh : OpenParam w h) :
    ∃ f, OpenParam w f ∧
      ∀ r i j m n y, val p r i → val q r j → val g i m → val h j n → val u y m → val v y n →
        val f r y := by
  obtain ⟨f,gf,ef⟩ := codedGraph (A := RealStream w) (T := RealStream w) H (graphSpace H w w)
    (Coupling p q g h u v) (couplingF 2 3 4 5 6 7 1 0) (push p (push q (push g (push h (push u (fun _ => v))))))
    (by intros; simp only [couplingS,push])
    (by
      intro r gr
      obtain ⟨i,ri⟩ := total a.fst gr
      obtain ⟨j,rj⟩ := total a.snd gr
      obtain ⟨m,im⟩ := total og.fn (typed a.fst ri).2
      obtain ⟨n,jn⟩ := total oh.fn (typed a.snd rj).2
      obtain ⟨y,ym,yn⟩ := b.pair m n (typed og.fn im).2 (typed oh.fn jn).2
      refine ⟨y,(typed b.fst ym).1,fun z =>
        ⟨?_,fun e => ⟨i,j,m,n,ri,rj,im,jn,e.symm ▸ ym,e.symm ▸ yn⟩⟩⟩
      rintro ⟨i',j',m',n',ri',rj',im',jn',zm,zn⟩
      have ei := unique a.fst ri' ri
      have ej := unique a.snd rj' rj
      subst i'; subst j'
      have em := unique og.fn im' im
      have en := unique oh.fn jn' jn
      subst m'; subst n'
      exact b.uniquePair H hw zm zn ym yn)
  refine ⟨f,⟨gf,?_,?_⟩,fun r i j m n y ri rj im jn ym yn =>
    (ef r y).mpr ⟨(typed a.fst ri).1,i,j,m,n,ri,rj,im,jn,ym,yn⟩⟩
  · intro r y k ry kw
    obtain ⟨_,i,j,m,n,ri,rj,im,jn,ym,yn⟩ := (ef r y).mp ry
    obtain ⟨k₁,w₁,g₁⟩ := og.continuous i m k im kw
    obtain ⟨k₂,w₂,g₂⟩ := oh.continuous j n k jn kw
    obtain ⟨l,lw,kl,kl'⟩ := jointLength H hw w₁ w₂
    refine ⟨l,lw,?_⟩
    intro r' y' e same
    obtain ⟨_,i',j',m',n',ri',rj',im',jn',ym',yn'⟩ := (ef r' y').mp e
    obtain ⟨L,R⟩ := (a.prefixEq r r' i j i' j' l ri rj ri' rj' lw).mp same
    exact (b.prefixEq y y' m n m' n' k ym yn ym' yn' kw).mpr
      ⟨g₁ i' m' im' (L.cut kl),g₂ j' n' jn' (R.cut kl')⟩
  · intro r y k ry kw
    obtain ⟨_,i,j,m,n,ri,rj,im,jn,ym,yn⟩ := (ef r y).mp ry
    obtain ⟨k₁,w₁,g₁⟩ := og.openMap i m k im kw
    obtain ⟨k₂,w₂,g₂⟩ := oh.openMap j n k jn kw
    obtain ⟨l,lw,kl,kl'⟩ := jointLength H hw w₁ w₂
    refine ⟨l,lw,?_⟩
    intro y' gy' same
    obtain ⟨m',ym'⟩ := total b.fst gy'
    obtain ⟨n',yn'⟩ := total b.snd gy'
    obtain ⟨L,R⟩ := (b.prefixEq y y' m n m' n' l ym yn ym' yn' lw).mp same
    obtain ⟨i',im',ii⟩ := g₁ m' (typed b.fst ym').2 (L.cut kl)
    obtain ⟨j',jn',jj⟩ := g₂ n' (typed b.snd yn').2 (R.cut kl')
    obtain ⟨r',ri',rj'⟩ := a.pair i' j' (typed og.fn im').1 (typed oh.fn jn').1
    exact ⟨r',(ef r' y').mpr ⟨(typed a.fst ri').1,i',j',m',n',ri',rj',im',jn',ym',yn'⟩,
      (a.prefixEq r r' i j i' j' k ri rj ri' rj' kw).mpr ⟨ii,jj⟩⟩


end IU4102.Native
