import IntervalReflect1636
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

theorem bounded (b : V.Product V.omegaTwo V.omegaTwo U) (m : V.Map I U V.omegaTwo)
    (ha : V.mem a V.omegaTwo) :
    ∃ z, V.mem z V.omegaTwo ∧ ∀ x i, Within V a x → Within V a i → V.mem (V.ev I (V.ordered x i)) z := by
  obtain ⟨Y,y⟩ := V.cartesian (V.succ a) (V.succ a)
  have q := Face.within_bound (inf_one V) V.laws.omegaTwo_spec ha
  have r := Face.within_sub (inf_two V).1.1 ha
  have sub : V.sub Y U := by
    intro x hx
    obtain ⟨i,j,u,v,rfl⟩ := (y _).mp hx
    exact pair_of b (r _ u) (r _ v)
  obtain ⟨W,w,l⟩ := image_sub (F:=V.ev I) (fun t => (DF.const _ I).ev t) Y V.omegaTwo
    (fun _ h => ev_mem m (sub _ h))
  have t : V.sub W V.omegaTwo := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := (w _).mp hx
    exact ev_mem m (sub _ hu)
  obtain ⟨z,hz,k⟩ := regular (inf_one V) V.laws.omegaTwo_spec t
    (IU16410.ZFCModel.trans l (product_low y (inf_one V) q q))
  exact ⟨z,hz,fun _ _ hx hi => k _ ((w _).mpr ⟨_,pair_of y hx hi,rfl⟩)⟩

theorem control (b : V.Product V.omegaTwo V.omegaTwo U) (m : V.Map A V.omegaTwo V.omegaTwo)
    (l : V.Map I U V.omegaTwo) (r : V.Map J U V.omegaTwo) :
    ∃ F, V.Map F V.omegaTwo V.omegaTwo ∧ Bounds V F I ∧ Bounds V F J ∧
      ∀ i, V.mem i V.omegaTwo → V.mem (V.ev A i) (V.ev F i) := by
  obtain ⟨R,t⟩ := V.defineRel V.omegaTwo V.omegaTwo (fun a z =>
    V.mem (V.ev A a) z ∧ ∀ x i, Within V a x → Within V a i →
      V.mem (V.ev I (V.ordered x i)) z ∧ V.mem (V.ev J (V.ordered x i)) z)
    (by unfold Within;cells1634)
  obtain ⟨F,f,p⟩ := select t (by
    intro a ha
    obtain ⟨x,hx,q⟩ := bounded b l ha
    obtain ⟨y,hy,s⟩ := bounded b r ha
    obtain ⟨z,hz,u,v⟩ := taller hx hy
    obtain ⟨w,hw,j,k⟩ := taller hz (ev_mem m ha)
    have trans := (inf_two V).1.1.2.1
    exact ⟨w,hw,k,fun a i e h =>
      ⟨trans _ hw _ j _ (trans _ hz _ u _ (q a i e h)),trans _ hw _ j _ (trans _ hz _ v _ (s a i e h))⟩⟩)
  refine ⟨F,f,?_,?_,?_⟩
  · intro i hi x y u v
    rw [ev_map f hi]
    exact ((p _ hi).2 _ _ u v).1
  · intro i hi x y u v
    rw [ev_map f hi]
    exact ((p _ hi).2 _ _ u v).2
  intro i hi
  rw [ev_map f hi]
  exact (p _ hi).1

theorem reflect_ladder (s : Guesses V D) (m : V.Map A V.omegaTwo V.omegaTwo) (H : V.obj) :
    ∃ L, V.mem L D ∧ ∀ i, V.mem i V.omegaOne → Good V H A (V.ev L i) := by
  obtain ⟨U,b⟩ := V.cartesian V.omegaTwo V.omegaTwo
  obtain ⟨I,u⟩ := picker b (R0 V H) A
  obtain ⟨J,v⟩ := picker b (R1 V H) A
  obtain ⟨F,f,l,r,k⟩ := control b m u.1 v.1
  obtain ⟨L,hL,t⟩ := s.guesses _ f
  refine ⟨L,hL,fun i hi => ?_⟩
  have h := ev_mem (s.shape _ hL).1.1 hi
  exact ⟨fun _ a => (inf_two V).1.1.2.1 _ h _ (t i hi _ a) _
    (k _ ((inf_two V).1.1.1 _ h _ a)),u.reflect l h (t i hi),v.reflect r h (t i hi)⟩

end Interval
end IU1636.Relative
