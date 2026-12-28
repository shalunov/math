import IntervalTags1636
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

def Inside (V : ZFCModel.{0}) (L i x : V.obj) :=
  V.mem (V.ev L i) x ∧ Within V (V.ev L (V.succ i)) x

def Colored (V : ZFCModel.{0}) (D J S F : V.obj) :=
  ∀ L, V.mem L D → ∀ i, V.mem i V.omegaOne → ∀ x, Inside V L i x →
    (V.atPair F x (V.ev J L) ↔ V.mem i S)

theorem within_level (o : V.Ordinal K) (u : V.mem y K) (r : Within V y x) (v : V.mem z x) :
    V.mem z y := by
  rcases (V.mem_succ _ _).mp r with p|rfl
  · exact o.2.1 _ u _ p _ v
  exact v

theorem no_overlap (m : Ladder V L) (hi : V.mem i V.omegaOne) (hj : V.mem j V.omegaOne)
    (s : Inside V L i x) (t : Inside V L j x) (l : V.mem i j) : False := by
  have u := successor (inf_one V) hi
  have w := within_level (inf_two V).1.1 (ev_mem m.1.1 u) s.2 t.1
  have sub : V.sub (V.succ i) j := by
    intro a ha
    exact ((V.mem_succ _ _).mp ha).elim (fun p => (inf_one V).1.1.2.1 _ hj _ l _ p)
      (fun e => e.symm ▸ l)
  rcases (inf_one V).1.1.2.2 _ _ u hj with e|e|e
  · rw [e] at w
    exact IU16410.not_self V _ w
  · exact IU16410.not_self V _ ((inf_two V).1.1.2.1 _ (ev_mem m.1.1 hj) _ (m.1.2 _ hj _ e) _ w)
  exact IU16410.not_self V _ (sub _ e)

theorem colors (g : Guesses V D) (w : Tags V D J) (S : V.obj) :
    ∃ F, Colored V D J S F := by
  obtain ⟨F,r⟩ := V.defineRel V.omegaTwo V.omegaTwo (fun x k =>
    ∃ L i, V.mem L D ∧ V.mem i V.omegaOne ∧ V.ev J L = k ∧ Inside V L i x ∧ V.mem i S)
    (by unfold Inside Within;cells1634)
  refine ⟨F,?_⟩
  intro L hL i hi x u
  have hx := Face.within_sub (inf_two V).1.1
    (ev_mem (g.shape _ hL).1.1 (successor (inf_one V) hi)) _ u.2
  rw [r.2 _ _ hx (ev_mem w.1 hL)]
  refine ⟨?_,fun p => ⟨L,i,hL,hi,rfl,u,p⟩⟩
  rintro ⟨M,j,hM,hj,e,t,p⟩
  obtain rfl := ev_inj w.1 w.2.1 hM hL e
  rcases (inf_one V).1.1.2.2 _ _ hi hj with rfl|l|l
  · exact p
  · exact (no_overlap (g.shape _ hM) hi hj u t l).elim
  exact (no_overlap (g.shape _ hM) hj hi t u l).elim

def Uniform (V : ZFCModel.{0}) (F i j k : V.obj) :=
  ∀ x, Within V j x → Within V x i → ¬ V.atPair F x k

def Pattern (V : ZFCModel.{0}) (H F A : V.obj) :=
  V.Map A V.omegaTwo V.omegaTwo ∧
  (∀ i j, V.mem j V.omegaTwo → V.mem i j →
    ((¬ V.atPair F i j → V.atPair (R0 V H) (V.ev A i) (V.ev A j)) ∧
     (V.atPair F i j → V.atPair (R1 V H) (V.ev A i) (V.ev A j)))) ∧
  ∀ i j k, V.mem k V.omegaTwo → V.mem j k → V.mem i j → Uniform V F i j k →
    S3 V H (V.ev A i) (V.ev A j) (V.ev A k)

end Interval
end IU1636.Relative
