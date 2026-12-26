import IU4103Recipe
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}
variable {Q θ R C D J U S T Z W B : V}

variable {A A' : V}

theorem ruleInj {x t C j t' C' j' : V} (p : rule x t C j) (q : rule x t' C' j') :
    t = t' ∧ C = C' ∧ j = j' := by
  obtain ⟨b,h,p⟩ := p
  obtain ⟨d,k,q⟩ := q
  obtain ⟨r,e⟩ := pairInj p q
  subst d
  exact ⟨r,pairInj h k⟩

theorem entryVector (p : entry w a θ A t C j) : vector j θ a := by
  obtain ⟨_,_,⟨_,_,_,r,_,_,g⟩,q⟩ := p
  exact (ruleInj r q).2.2 ▸ g

theorem earlierEntry (p : earlier w a θ t A A') (bt : b ∈ t) :
    entry w a θ A b C j → entry w a θ A' b C j := by
  rintro ⟨x,h,r,⟨z,k,l⟩⟩
  exact ⟨x,(p b bt x r ⟨z,l⟩).mp h,r,z,k,l⟩

theorem earlierSymm (p : earlier w a θ t A A') : earlier w a θ t A' A :=
  fun k h x r g => (p k h x r g).symm

theorem earlierRows (p : earlier w a θ t A A') :
    rows w a θ A t C b e B W → rows w a θ A' t C b e B W := by
  rintro ⟨g,l⟩
  refine ⟨g,fun n f => (l n f).trans (and_congr_right fun _ => ⟨?_,?_⟩)⟩
  · rintro ⟨U,y,D,k,m,yt,q,d,h⟩
    exact ⟨U,y,D,k,m,yt,q,d,earlierEntry p yt h⟩
  · rintro ⟨U,y,D,k,m,yt,q,d,h⟩
    exact ⟨U,y,D,k,m,yt,q,d,earlierEntry (earlierSymm p) yt h⟩

theorem earlierRecipe (p : earlier w a θ t A A') :
    recipe w a θ R Q e l A t C j → recipe w a θ R Q e l A' t C j := by
  rintro (z|⟨b,J,h,bt,k,u,v⟩)
  · exact .inl z
  refine .inr ⟨b,J,h,bt,k,earlierEntry p bt u,?_⟩
  rcases v with o|⟨lim',lb,B,W,s,r,m⟩
  · exact .inl o
  · exact .inr ⟨lim',lb,B,W,s,earlierRows p r,m⟩

theorem criterionReads (p : earlier w a θ t A A') (g : grade x t) :
    criterion w a θ R Q e l A x → criterion w a θ R Q e l A' x := by
  rintro ⟨i,C,j,⟨z,k,r⟩,h⟩
  obtain ⟨_,b⟩ := g
  have it := (pairInj r b).1
  subst i
  exact ⟨t,C,j,⟨z,k,r⟩,earlierRecipe p h⟩

def exactTable (w a θ R Q e l A : V) :=
  ∀ t C j, le t a → capList w θ a C →
    (entry w a θ A t C j ↔ vector j θ a ∧ recipe w a θ R Q e l A t C j)

theorem buildTable (H : ZF V) (oa : ord a) (w θ R Q e l : V) :
    ∃ A, exactTable w a θ R Q e l A := by
  let p := criterionF 2 3 4 5 6 7 8 1 0
  let env := push w (push a (push θ (push R (push Q (push e (fun _ => l))))))
  have ev (T x : V) : stepAt p env T x ↔ criterion w a θ R Q e l T x := by
    simp only [stepAt,p,env,criterionS,push]
  obtain ⟨A,_,k⟩ := capRecursion (w:=w) (θ:=θ) H oa p env (by
    intro i _ x _ gx T W m
    exact (ev T x).trans ((Iff.intro (criterionReads m gx)
      (criterionReads (earlierSymm m) gx)).trans (ev W x).symm))
  refine ⟨A,?_⟩
  intro t C j ta c
  constructor
  · intro e'
    have g := entryVector e'
    obtain ⟨x,hx,_,r⟩ := e'
    obtain ⟨i,D,f,q,m⟩ := (ev A x).mp ((k t C j x ta c g r).mp hx)
    obtain ⟨rfl,rfl,rfl⟩ := ruleInj r q
    exact ⟨g,m⟩
  · rintro ⟨g,h⟩
    obtain ⟨z,pz⟩ := pairExists H C j
    obtain ⟨x,px⟩ := pairExists H t z
    have r : rule x t C j := ⟨z,pz,px⟩
    exact ⟨x,(k _ _ _ _ ta c g r).mpr ((ev A x).mpr ⟨t,C,j,r,h⟩),
      ⟨t,C,j,r,ta,c,g⟩,r⟩
end IU4103
