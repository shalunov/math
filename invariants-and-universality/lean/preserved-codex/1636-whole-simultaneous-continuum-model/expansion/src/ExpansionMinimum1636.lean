import ExpansionRepresent1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Expansion
open Multiplication Language
open IU16410 (Sets)
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

theorem upper (u : ScaleAt V T) (g : Ground V.toSets K A B e)
    (l : Alphabet V.toSets K L) (E : V.obj) :
    ∃ U, Covers V.toSets K A B e L E U ∧ V.AtMost U T := by
  obtain ⟨S,s,b,r⟩ := count_all u
  obtain ⟨U,h,q⟩ := image_family (V:=V) (φ:=fun H => V.ordered (obj V H) (π₁ V H))
    (fun t => (fieldDF V false t).ordered (fieldDF V true t)) S
  refine ⟨U,⟨?_,?_⟩,IU16410.ZFCModel.trans q b⟩
  · intro H t
    obtain ⟨W,k,rfl⟩ := (h H).mp t
    exact ⟨_,_,rfl,from_semi (s _ k).1,(s _ k).2⟩
  intro X o H M z j
  obtain ⟨a,w⟩ := to_algebra g l z
  obtain ⟨W,m,f⟩ := r X _ (binary a.df V.empty) a.prod a.assoc j ⟨_,a.mem⟩
  exact ⟨_,_,(h _).mpr ⟨W,m,rfl⟩,(w.hom (s _ m).1).mpr f⟩

theorem lower (g : Guesses V D) (u : ScaleAt V T) (a : Ground V.toSets K A B e)
    (b : V.AtMost K V.omegaTwo) (l : Alphabet V.toSets K L) (n : FailsTriple V.toSets K A B e L E)
    (r : Covers V.toSets K A B e L E U) : V.AtMost T U := by
  by_contra bad
  obtain ⟨X,o,H,M,j,x,z,y,hx,hz,hy,q⟩ := n
  obtain ⟨h,m⟩ := to_algebra a l j
  rw [m.same hx hz,m.same (h.prod hx hz) hy] at q
  let s : Seed V := ⟨X,act V H V.empty,o,x,z,y,V.empty,binary h.df _,h.prod,h.zero,hx,hz,hy,q⟩
  obtain ⟨Y,k,f,w,c,t⟩ := omit_expansion g u (ambient r.1) bad s h.df h.closed
    (alphabet_low l b) rfl (symbol_mul l)
  obtain ⟨W,i,p,d⟩ := (h.power a f w c).into a r k
  exact t W i p d

theorem minimum (g : Guesses V D) (u : ScaleAt V T) (a : Ground V.toSets K A B e)
    (b : V.AtMost K V.omegaTwo) (l : Alphabet V.toSets K L) (n : FailsTriple V.toSets K A B e L E) :
    Exact V.toSets K A B e L E T := by
  obtain ⟨U,r,w⟩ := upper u a l E
  exact ⟨⟨U,r,antisymm w (lower g u a b l n r)⟩,fun _ h => lower g u a b l n h⟩

theorem negative (g : Guesses V D) (u : ScaleAt V T) : NegativeAssoc V.toSets := by
  intro W p K A B e a b
  obtain rfl := next_unique u.1 p
  obtain ⟨L,l⟩ := alphabet V K
  exact ⟨L,l,fun _ n => minimum g u a b l n⟩

end Expansion
end Interval
end IU1636.Relative
