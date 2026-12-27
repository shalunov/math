import IU11122Flatten

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

variable {ρ m : V.obj}

def RowKey (V : ZFCModel.{0}) (L d U Z ρ n a : V.obj) :=
  ∃ m u T w t, V.atPair d n m ∧ V.atPair U n u ∧ V.atPair Z n T ∧
    V.atPair L a (V.ordered m (V.ordered w t)) ∧ Translation V ρ u T w t

theorem dRowKey (V : ZFCModel.{0}) (L d U Z ρ n a : Nat) :
    V.D (fun z => RowKey V (z L) (z d) (z U) (z Z) (z ρ) (z n) (z a)) := by
  unfold RowKey
  repeat' first | apply dTranslation | apply D.both | apply D.some | apply D.atPair
  treeCode V

def Serialized (V : ZFCModel.{0}) (k J L s d U Z l ρ e : V.obj) :=
  Offsets V k s J l ρ ∧ V.Map e V.omega V.omega ∧
    ∀ n, V.mem n V.omega → ∃ a, V.atPair e n a ∧ RowKey V L d U Z ρ n a

theorem dSerialized (V : ZFCModel.{0}) (k J L s d U Z l ρ e : Nat) :
    V.D (fun z => Serialized V (z k) (z J) (z L) (z s) (z d) (z U) (z Z) (z l) (z ρ) (z e)) := by
  unfold Serialized
  apply D.both (dOffsets V k s J l ρ)
  apply D.both (liftgraph (tIndex V e) (tOmega V) (tOmega V))
  apply D.every; apply D.imp (liftatom (tIndex V 0) (tOmega V))
  apply D.some; apply D.both (D.atPair V (e+1+1) 1 0)
  apply dRowKey

theorem serialize (cart : ProdSet V.toSets k V.omega j) (sj : V.sub s j)
    (ls : ListedRows V k s) (lx : Lexicon V J A L) (full : ∀ a, IsLetter V J a → V.mem a A)
    (tab : Tables V s y c ν q h d f U H) (pack : Packed V d U H Z) :
    ∃ l ρ e, Serialized V k J L s d U Z l ρ e := by
  obtain ⟨l,ρ,ofst⟩ := offsets_exists cart sj ls lx.1.1
  obtain ⟨R,hR⟩ := V.relate V.omega V.omega (push L (push d (push U (push Z (V.env ρ)))))
    (fun z => RowKey V (z 2) (z 3) (z 4) (z 5) (z 6) (z 0) (z 1)) (dRowKey V 5 6 7 8 9 0 1)
  obtain ⟨_,mz⟩ := pack.graphs
  obtain ⟨_,rows⟩ := pack.rows
  obtain ⟨e,me,he⟩ := select hR (by
    intro n hn
    have mm := tab.dy.map.2 _ hn
    obtain ⟨w,t,lt',tr⟩ := flatten ofst (tab.finite _ hn) (rows _ hn).1 mm.1
      (N.pos.mp (tab.dy.pos ⟨n,hn⟩))
    obtain ⟨a,ma,eq⟩ := lx.2.2 _ (full _ ⟨_,_,_,rfl,lt'⟩)
    exact ⟨a,ma,_,_,_,_,_,mm.2,(tab.supports.2 _ hn).2,(mz.2 _ hn).2,
      eq ▸ (lx.2.1.2 _ ma).2,tr⟩)
  exact ⟨l,ρ,e,ofst,me,fun n hn => ⟨_,(me.2 _ hn).2,he n hn⟩⟩

theorem decode_serialized (ser : Serialized V k J L s d U Z l ρ e)
    (tab : Tables V s y c ν q h d f U H) (pack : Packed V d U H Z) (hn : V.mem n V.omega) :
    ∃ w t, Digit V L e n (V.app d n) w t ∧ Translation V ρ (V.app U n) (V.app Z n) w t := by
  obtain ⟨a,ea,m,u,T,w,t,em,eu,et,la,tr⟩ := ser.2.2 n hn
  obtain ⟨_,mz⟩ := pack.graphs
  rw [map_at tab.dy.map em,map_at tab.supports eu,map_at mz et]
  exact ⟨w,t,⟨_,ea,la⟩,tr⟩

end
end IU11122
