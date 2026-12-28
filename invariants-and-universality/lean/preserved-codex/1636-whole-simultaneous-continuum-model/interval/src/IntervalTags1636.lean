import IntervalClosure1636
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

def Tags (V : ZFCModel.{0}) (D J : V.obj) :=
  V.Map J D V.omegaTwo ∧ V.InjOn J D ∧
    ∀ L, V.mem L D → ∀ i, V.mem i V.omegaOne → V.mem (V.ev L i) (V.ev J L)

theorem high_copies (b : V.Product D V.omegaTwo B) (f : V.Map I B V.omegaTwo)
    (j : V.InjOn I B) (m : V.mem L D) (k : V.mem z V.omegaTwo) :
    ∃ i, V.mem i V.omegaTwo ∧ V.mem z (V.ev I (V.ordered L i)) := by
  by_contra no
  have u (i) (hi : V.mem i V.omegaTwo) : V.mem (V.ev I (V.ordered L i)) (V.succ z) := by
    rcases (inf_two V).1.1.2.2 _ _ (ev_mem f (pair_of b m hi)) k with e|e|e
    · exact (V.mem_succ _ _).mpr (.inr e)
    · exact (V.mem_succ _ _).mpr (.inl e)
    exact (no ⟨i,hi,e⟩).elim
  obtain ⟨F,w,t⟩ := V.func V.omegaTwo (V.succ z) (fun i => V.ev I (V.ordered L i))
    (by cells1634) u
  apply smaller (inf_two V).1 V.laws.omegaTwo_spec.2.1
  apply IU16410.ZFCModel.trans _ (Face.within_bound (inf_one V) V.laws.omegaTwo_spec k)
  refine ⟨F,w,?_⟩
  intro i l hi hl eq
  rw [←ev_map w hi,←ev_map w hl,t _ hi,t _ hl] at eq
  exact (ordered_inj (M:=V) (ev_inj f j (pair_of b m hi) (pair_of b m hl) eq)).2

theorem tags (s : Guesses V D) : ∃ J, Tags V D J := by
  obtain ⟨B,b⟩ := V.cartesian D V.omegaTwo
  obtain ⟨I,f,j⟩ := product_low b (inf_two V) s.size (V.refl_bound _)
  obtain ⟨U,u⟩ := V.defineRel D V.omegaTwo (fun L z =>
    (∃ i, V.mem i V.omegaTwo ∧ V.ev I (V.ordered L i) = z) ∧
    ∀ i, V.mem i V.omegaOne → V.mem (V.ev L i) z) (by cells1634)
  obtain ⟨J,h,w⟩ := select u (by
    intro L hL
    have g := (s.shape _ hL).1.1
    obtain ⟨Y,a,k⟩ := image_sub (F:=V.ev L) (fun t => (DF.const _ L).ev t)
      V.omegaOne V.omegaTwo (fun _ e => ev_mem g e)
    have sub : V.sub Y V.omegaTwo := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := (a _).mp hy
      exact ev_mem g hi
    obtain ⟨z,hz,t⟩ := regular (inf_one V) V.laws.omegaTwo_spec sub k
    obtain ⟨i,hi,e⟩ := high_copies b f j hL hz
    have v := ev_mem f (pair_of b hL hi)
    exact ⟨_,v,⟨i,hi,rfl⟩,fun l hl => (inf_two V).1.1.2.1 _ v _ e _ (t _ ((a _).mpr ⟨_,hl,rfl⟩))⟩)
  refine ⟨J,h,?_,?_⟩
  · intro L M hL hM eq
    obtain ⟨i,hi,l⟩ := (w _ hL).1
    obtain ⟨k,hk,r⟩ := (w _ hM).1
    exact (ordered_inj (M:=V) (ev_inj f j (pair_of b hL hi) (pair_of b hM hk)
      (l.trans (eq.trans r.symm)))).1
  intro L hL i hi
  rw [ev_map h hL]
  exact (w _ hL).2 _ hi

theorem successor {B : V.obj} (b : V.InfiniteCard B) (h : V.mem i B) : V.mem (V.succ i) B := by
  obtain ⟨z,hz,ij⟩ := larger b h
  have sub : V.sub (V.succ i) z := by
    intro x hx
    rcases (V.mem_succ _ _).mp hx with p|rfl
    · exact b.1.1.2.1 _ hz _ ij _ p
    exact ij
  rcases ord_compare (Bare.ord_succ ((Syntax.ordinary_iff _).mp ((Syntax.constants_iff _).mp ((Syntax.models_zfc _).mpr V.laws)).1) (ord_mem b.1.1 h)) (ord_mem b.1.1 hz) with q|q
  · have e := V.laws.ext _ _ (fun x => Iff.intro (sub x) (q x))
    exact e.symm ▸ hz
  exact b.1.1.1 _ hz _ q

end Interval
end IU1636.Relative
