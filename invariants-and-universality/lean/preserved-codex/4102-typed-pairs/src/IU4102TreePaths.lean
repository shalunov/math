import IU4102TreeCoherence
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}

def CarriesPath (w L W U i p q : V) : Prop :=
  ∀ n r k l, PhysicalLocation w L W i p n r k → PhysicalLocation w L W i q n r l → rel U r k l

theorem TreeAction.pathExact (H : ZF V) (per : TreeAction w a L W U)
    (trees : AddressTrees w a L W) (ia : i ∈ a) (li : lim i)
    (gp : maps p w w) (gq : maps q w w) :
    MovedPath w L W U i p q ↔ CarriesPath w L W U i p q := by
  have hw := trees.nats
  constructor
  · intro path n r k l pk ql
    obtain ⟨t,e,nr,pt,re,tk⟩ := pk
    obtain ⟨d,dw,nd,pt'⟩ := pt
    have nw := (omegaOrd H hw).1 d dw n (succMem nd)
    obtain ⟨ge,oe,_⟩ := trees.decode ia nr nd re
    have ra := trees.height.1 i ia r (ladderRankBelow trees.ladders nr)
    obtain ⟨m,km⟩ := per.defined ra (typed ge tk).2
    obtain ⟨h,hm⟩ := oe m (per.types km).2.2
    have moved : MovedWord w L W U i p n h :=
      ⟨r,k,m,e,⟨t,e,nr,⟨d,dw,nd,pt'⟩,re,tk⟩,km,re,hm⟩
    have qm : PhysicalLocation w L W i q n r m :=
      ⟨h,e,nr,per.pathPrefix H trees ia li gp path n nw h moved,re,hm⟩
    exact (physicalLocationUnique H hw trees.ladders (trees.wordBank ia) qm ql).2 ▸ km
  · intro carry
    refine ⟨gq,?_⟩
    intro n y
    have step (nw : n ∈ w) : MovedDigit w L W U i p n y ↔ val q n y := by
      obtain ⟨r,nr⟩ := (trees.spaced.omegaSlots i ia li n).mpr nw
      obtain ⟨k,_,pk⟩ := trees.locate H ia gp nr nw
      obtain ⟨l,_,ql⟩ := trees.locate H ia gq nr nw
      have kl := carry n r k l pk ql
      obtain ⟨t,e,_,⟨d,_,nd,pt⟩,re,tl⟩ := ql
      have moved : MovedWord w L W U i p n t := ⟨r,k,l,e,pk,kl,re,tl⟩
      refine ⟨?_,fun ny => ⟨t,moved,(valPast pt).mpr ⟨succMem nd,ny⟩⟩⟩
      rintro ⟨h,wh,hy⟩
      have eh := trees.wordUnique H per.toSlotBank ia nw wh moved
      subst h
      exact valSub (pastSub pt) hy
    exact ⟨fun ny => ⟨(typed gq ny).1,(step (typed gq ny).1).mpr ny⟩,
      fun h => (step h.1).mp h.2⟩

theorem TreeAction.pathReverse (H : ZF V) (per : TreeAction w a L W U)
    (inv : TreeAction w a L W U') (rev : ∀ i l k, rel U' i l k ↔ rel U i k l)
    (trees : AddressTrees w a L W) (ia : i ∈ a) (li : lim i)
    (gp : maps p w w) (gq : maps q w w) :
    MovedPath w L W U i p q ↔ MovedPath w L W U' i q p := by
  rw [per.pathExact H trees ia li gp gq, inv.pathExact H trees ia li gq gp]
  exact ⟨fun e n r l k ql pk => (rev r l k).mpr (e n r k l pk ql),
    fun e n r k l pk ql => (rev r l k).mp (e n r l k ql pk)⟩

theorem TreeAction.allPaths (H : ZF V) (per : TreeAction w a L W U)
    (trees : AddressTrees w a L W) (ia : i ∈ a) (li : lim i) :
    ∃ r, graph r (RealStream w) (RealStream w) ∧ inj r ∧ onto r (RealStream w) ∧
      ∀ p q, maps p w w → maps q w w →
        (val r p q ↔ CarriesPath w L W U i p q) := by
  obtain ⟨r,gr,read⟩ := codedGraph (A := RealStream w) (T := RealStream w) H (graphSpace H w w)
    (MovedPath w L W U i) (movedPathF 2 3 4 5 6 1 0)
    (push w (push L (push W (push U (fun _ => i))))) (by intros; simp only [movedPathS,push])
    (fun _ gp => per.movePath H trees ia li gp)
  obtain ⟨U',inv,rev⟩ := per.inverse H
  refine ⟨r,gr,?_,?_,fun p q gp gq => (read p q).trans
    ((and_iff_right gp).trans (per.pathExact H trees ia li gp gq))⟩
  · intro p t q pq tq
    have gq := (typed gr pq).2
    obtain ⟨s,_,eq⟩ := inv.movePath H trees ia li gq
    have ep := (eq p).mp ((per.pathReverse H inv rev trees ia li (typed gr pq).1 gq).mp
      ((read p q).mp pq).2)
    have et := (eq t).mp ((per.pathReverse H inv rev trees ia li (typed gr tq).1 gq).mp
      ((read t q).mp tq).2)
    exact ep.trans et.symm
  · intro q gq
    obtain ⟨p,gp,ep⟩ := inv.movePath H trees ia li gq
    exact ⟨p,(read p q).mpr ⟨gp,(per.pathReverse H inv rev trees ia li gp gq).mpr
      ((ep p).mpr rfl)⟩⟩


end IU4102.Native
