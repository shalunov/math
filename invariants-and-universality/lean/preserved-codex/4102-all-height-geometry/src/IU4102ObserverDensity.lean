import IU4102ObserverClopen
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w z J T s h h' h'' d i j k n m q x y v r p l u b D A : V}

def ReplyTest (w J S i h x : V) : Prop :=
  TraceAgrees J h x → ∃ m, ReplyFits w J S x i h m

theorem MoveIndex.replyOpen (H : ZF V) (index : MoveIndex w J) (hw : omega w)
    (gs : strategy w s) (iw : i ∈ w) (gh : maps h i w) (good : ReplyTest w J s i h x) :
    ∃ k, k ∈ w ∧ ∀ y, SameWord x y k → ReplyTest w J s i h y := by
  by_cases ex : TraceAgrees J h x
  · obtain ⟨m,mw,p,j,u,r,ap,ij,pu,ar,tr⟩ := good ex
    obtain ⟨j',jw,ij'⟩ := hw.1.2 i iw
    have ej := succEq H ij' ij
    subst j'
    obtain ⟨l,lw,jl⟩ := hw.1.2 j jw
    have gp := appendMaps H gh ij mw ap
    have gr := appendMaps H gp jl (typed gs pu).2 ar
    obtain ⟨k,kw,cut⟩ := index.clopen H hw lw gr
    exact ⟨k,kw,fun y eq _ => ⟨m,mw,p,j,u,r,ap,ij,pu,ar,(cut x y eq).mp tr⟩⟩
  · obtain ⟨k,kw,cut⟩ := index.clopen H hw iw gh
    exact ⟨k,kw,fun y eq hy => (ex ((cut x y eq).mpr hy)).elim⟩

theorem MoveIndex.replyDense (H : ZF V) (index : MoveIndex w J) (hw : omega w)
    (gs : strategy w s) (iw : i ∈ w) (gh : maps h i w) (gx : maps x w w) (kw : k ∈ w) :
    ∃ y, maps y w w ∧ SameWord x y k ∧ ReplyTest w J s i h y := by
  by_cases ex : TraceAgrees J h x
  · have ow := omegaOrd H hw
    obtain ⟨q,pq⟩ := pastExists H x k
    have gq := pastMaps gx (ow.1 k kw) pq
    obtain ⟨m,qm⟩ := total index.table (show history w q from ⟨k,kw,gq⟩)
    have mw := (typed index.table qm).2
    obtain ⟨j,jw,ij⟩ := hw.1.2 i iw
    obtain ⟨l,lw,jl⟩ := hw.1.2 j jw
    obtain ⟨p,ap⟩ := appendExists H h i m
    have gp := appendMaps H gh ij mw ap
    obtain ⟨u,pu⟩ := total gs (show history w p from ⟨j,jw,gp⟩)
    obtain ⟨r,ar⟩ := appendExists H p j u
    have gr := appendMaps H gp jl (typed gs pu).2 ar
    obtain ⟨y,gy,tr⟩ := index.traceExists H hw gr (ow.1 l lw)
    refine ⟨y,gy,?_,fun _ => ⟨m,mw,p,j,u,r,ap,ij,pu,ar,tr⟩⟩
    have tp := tr.restrict (ordMember ow jw) (appendIsPast H gp ar)
    have ph := appendIsPast H gh ap
    have ty := tp.restrict (ordMember ow iw) ph
    intro n v nk
    obtain ⟨a,na⟩ := total gq nk
    have nx := ((valPast pq).mp na).2
    have ny : val y n a := by
      by_cases used : ∃ t b, MoveEntry J h t n b
      · obtain ⟨t,b,tb⟩ := used
        obtain ⟨v,nv⟩ := index.firstOfWrite H hw gh (ow.1 i iw) tb
        exact (unique gx (ex n v nv) nx) ▸ ty n v nv
      · exact tp n a ⟨i,⟨m,(appendRead H ap).mpr (.inr ⟨rfl,rfl⟩),.inl ⟨q,qm,na⟩⟩,
          fun t ti ⟨b,tb⟩ => used ⟨t,b,(movePrefix ph).mpr ⟨ti,tb⟩⟩⟩
    exact ⟨fun xv => (unique gx nx xv) ▸ ny,fun yv => (unique gy ny yv) ▸ nx⟩
  · exact ⟨x,gx,.refl x k,fun h => (ex h).elim⟩


end IU4102.Native
