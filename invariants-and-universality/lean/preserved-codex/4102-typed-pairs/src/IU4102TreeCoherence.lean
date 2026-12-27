import IU4102TreeWord
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}

theorem TreeAction.coherent (H : ZF V) (per : TreeAction w a L W U)
    (trees : AddressTrees w a L W) (ia : i ∈ a) (mw : m ∈ w) (nw : n ∈ w)
    (mn : succ m n) (wt : MovedWord w L W U i p n t) (wh : MovedWord w L W U i p m h) :
    past t n h := by
  have hw := trees.nats
  obtain ⟨d,_,nd⟩ := hw.1.2 n nw
  have gt := trees.wordType ia nd wt
  obtain ⟨r,k,l,e,pk,kl,re,tl⟩ := wt
  obtain ⟨b,x,y,g,px,xy,bg,hy⟩ := wh
  have par := (per.parent r b k l x y kl xy).mp (physicalLocationParent H ia nw mw mn pk px)
  obtain ⟨_,_,nr,_⟩ := pk
  obtain ⟨_,_,mb,_⟩ := px
  obtain ⟨u,tu⟩ := pastExists H t n
  have bank := trees.decode ia mb mn bg
  obtain ⟨v,uv⟩ := total bank.1 (pastMaps gt (fun j jn => (nd j).mpr (.inl jn)) tu)
  have other : PhysicalParent w a L W r l b v :=
    ⟨n,m,t,u,e,g,⟨i,ia,nw,mw,mn,nr,mb⟩,re,tl,tu,bg,uv⟩
  have ev := (physicalParentUnique H hw trees.ladders trees.spaced trees.words other par).2
  subst v
  exact (bank.2.2 u h y uv hy) ▸ tu

def MovedDigit (w L W U i p n y : V) : Prop :=
  ∃ t, MovedWord w L W U i p n t ∧ val t n y

def movedDigitF (w L W U i p n y : Nat) : F :=
  ex (both (movedWordF (w+1) (L+1) (W+1) (U+1) (i+1) (p+1) (n+1) 0)
    (valF 0 (n+1) (y+1)))

theorem movedDigitS (s : Nat → V) (w L W U i p n y : Nat) :
    sat (movedDigitF w L W U i p n y) s ↔
      MovedDigit (s w) (s L) (s W) (s U) (s i) (s p) (s n) (s y) := by
  simp only [movedDigitF,MovedDigit,exS,andS,movedWordS,valS,push]

def MovedPath (w L W U i p q : V) : Prop :=
  maps q w w ∧ ∀ n y, val q n y ↔ n ∈ w ∧ MovedDigit w L W U i p n y

def movedPathF (w L W U i p q : Nat) : F :=
  both (mapsF q w w) (.all (.all (iffF (valF (q+2) 1 0)
    (both (.mem 1 (w+2)) (movedDigitF (w+2) (L+2) (W+2) (U+2) (i+2) (p+2) 1 0)))))

theorem movedPathS (s : Nat → V) (w L W U i p q : Nat) :
    sat (movedPathF w L W U i p q) s ↔
      MovedPath (s w) (s L) (s W) (s U) (s i) (s p) (s q) := by
  simp only [movedPathF,MovedPath,andS,mapsS,iffS,sat,valS,movedDigitS,push]

theorem TreeAction.movePath (H : ZF V) (per : TreeAction w a L W U)
    (trees : AddressTrees w a L W) (ia : i ∈ a) (li : lim i) (gp : maps p w w) :
    ∃ q, maps q w w ∧ ∀ x, MovedPath w L W U i p x ↔ x = q := by
  obtain ⟨q,gq,eq⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (MovedDigit w L W U i p) (movedDigitF 2 3 4 5 6 7 1 0)
    (push w (push L (push W (push U (push i (fun _ => p)))))) (by intros; simp only [movedDigitS,push])
    (by
      intro n nw
      obtain ⟨d,_,nd⟩ := trees.nats.1.2 n nw
      obtain ⟨t,wt⟩ := trees.moved H per.toSlotBank ia li gp nw
      have gt := trees.wordType ia nd wt
      obtain ⟨y,ny⟩ := total gt (succMem nd)
      refine ⟨y,(typed gt ny).2,fun v =>
        ⟨?_,fun e => ⟨t,wt,e.symm ▸ ny⟩⟩⟩
      rintro ⟨h,wh,nv⟩
      have et := trees.wordUnique H per.toSlotBank ia nw wh wt
      subst h
      exact unique gt nv ny)
  exact ⟨q,gq,fun x => ⟨fun h => graphValUnique H h.1 gq fun n y =>
    (h.2 n y).trans (eq n y).symm,fun e => e.symm ▸ (show MovedPath w L W U i p q from ⟨gq,eq⟩)⟩⟩

theorem TreeAction.pathPrefix (H : ZF V) (per : TreeAction w a L W U)
    (trees : AddressTrees w a L W) (ia : i ∈ a) (li : lim i)
    (gp : maps p w w) (path : MovedPath w L W U i p q) :
    ∀ n, n ∈ w → ∀ t, MovedWord w L W U i p n t → PhysicalPrefix w q n t := by
  have hw := trees.nats
  let good := fun n : V => ∀ t, MovedWord w L W U i p n t → PhysicalPrefix w q n t
  have extend (n : V) (nw : n ∈ w) (earlier : ∀ m, m ∈ w → succ m n → good m) : good n := by
    intro t wt
    obtain ⟨d,dw,nd⟩ := hw.1.2 n nw
    have gt := trees.wordType ia nd wt
    refine ⟨d,dw,nd,pastEq H path.1 gt ?_⟩
    intro a at'
    obtain ⟨j,y,jd,_,pair'⟩ := gt.1 a at'
    have jy : val t j y := ⟨a,at',pair'⟩
    have qy : val q j y := by
      rcases (nd j).mp jd with jn|rfl
      · rcases natCases H hw n nw with zn|⟨m,mw,mn⟩
        · exact (zn j jn).elim
        obtain ⟨h,wh⟩ := trees.moved H per.toSlotBank ia li gp mw
        have hn := per.coherent H trees ia mw nw mn wt wh
        obtain ⟨_,_,_,ph⟩ := earlier m mw mn h wh
        exact valSub (pastSub ph) ((valPast hn).mpr ⟨jn,jy⟩)
      · exact (path.2 j y).mpr ⟨nw,t,wt,jy⟩
    obtain ⟨a',aq,pair''⟩ := qy
    exact (pairEq H pair'' pair') ▸ aq
  exact stepInduction H hw good
    (.all (.imp (movedWordF 2 3 4 5 6 7 1 0) (physicalPrefixF 2 8 1 0)))
    (push w (push L (push W (push U (push i (push p (fun _ => q)))))))
    (by intro; simp only [good,sat,movedWordS,physicalPrefixS,push])
    (fun n nw zn => extend n nw fun m _ mn => (zn m (succMem mn)).elim)
    (fun m n _ nw mn ih => extend n nw fun m' _ mn' => (predEq H mn mn') ▸ ih)


end IU4102.Native
