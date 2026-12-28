import GlassChain1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Glass
open Tail (Book)
open Palette
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize Within Ranks rankAt ranks)
variable {e f l h n a b c : V.obj}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}
open IU1634.Syntax.LMSW (Square)

variable {U I N D E M w u' i' j' : V.obj}
open IU16410 (FiniteSet)
namespace System
variable {s : System V}

theorem finite_pic {F : V.obj → V.obj} (d : InternalFn V F) (w : FiniteSet V H)
    (u : ∀ i, V.mem i H → V.mem (F i) X) :
    ∃ S, FiniteSet V S ∧ V.sub S X ∧ ∀ i, V.mem i H → V.mem (F i) S := by
  obtain ⟨S,k,b⟩ := image_sub d H X u
  obtain ⟨_,h,v⟩ := w
  refine ⟨_,finite_of_le (IU16410.ZFCModel.trans b (IU16410.small_of_equinum v)) h,?_,
    fun _ m => (k _).mpr ⟨_,m,rfl⟩⟩
  intro x hx
  obtain ⟨_,m,rfl⟩ := (k _).mp hx
  exact u _ m

theorem fresh {F : V.obj → V.obj} (d : InternalFn V F) (w : FiniteSet V H)
    (u : ∀ i, V.mem i H → V.mem (F i) V.omega) :
    ∃ n, V.mem n V.omega ∧ ∀ i, V.mem i H → F i ≠ n := by
  obtain ⟨S,⟨j,h,e⟩,_,v⟩ := finite_pic d w u
  by_contra no
  apply smaller V.omega_card h
  apply IU16410.ZFCModel.trans _ (IU16410.small_of_equinum e)
  apply sub_bound
  intro n hn
  by_contra g
  exact no ⟨n,hn,fun _ k t => g (t ▸ v _ k)⟩

theorem column (d : V.Product V.omegaTwo V.omega X)
    (c : Partial V X V.omega C) (w : FiniteSet V S) (u : V.sub S V.omegaTwo)
    (hx : V.mem x V.omegaTwo) :
    ∃ r k, Refines (add V X V.omega) r C ∧ V.mem k V.omega ∧ bit V r x k V.one ∧
      ∀ i, V.mem i S → i ≠ x → bit V r i k V.empty := by
  obtain ⟨D,l,⟨n,hn,f⟩,v⟩ := id c
  obtain ⟨k,hk,j⟩ := fresh (fieldDF V true) (finite_of_le f hn) (by
    intro t ht
    obtain ⟨_,_,_,b,rfl⟩ := (d _).mp (l _ ht)
    simpa only [π₁_pair] using b)
  let I := join V S (V.singleton x)
  have b : V.sub I V.omegaTwo := by
    intro i hi
    rcases (join_iff _ _ _ _).mp hi with a|a
    · exact u _ a
    rwa [(V.singleton_iff_mem _ _).mp a]
  obtain ⟨Y,p,y,read⟩ := finite_pic (F:=fun i => V.ordered i k)
    (fun t => t.ordered (DF.const _ k)) (finite_union w (V.finite_single x))
    (fun _ h => pair_of d (b _ h) hk)
  obtain ⟨Z,g⟩ := V.defineSet Y (fun i => ∃ a, V.mem a I ∧ i = V.ordered a k) (by cells1634)
  have sz := finite_sub (A:=Z) (fun _ h => ((g _).mp h).1) p
  obtain ⟨R,a⟩ := V.defineRel Z V.two (fun i b =>
    (i = V.ordered x k ∧ b = V.one) ∨ (¬ i = V.ordered x k ∧ b = V.empty)) (by cells1634)
  obtain ⟨P,m,h⟩ := select a (by
    intro i _
    by_cases eq : i = V.ordered x k
    · exact ⟨_,(two_tags V).2.1,.inl ⟨eq,rfl⟩⟩
    exact ⟨_,(two_tags V).1,.inr ⟨eq,rfl⟩⟩)
  obtain ⟨t,ht,e⟩ := sz
  have good : Partial V X V.omega P :=
    ⟨Z,fun _ f => y _ ((g _).mp f).1,⟨_,ht,IU16410.small_of_equinum e⟩,m⟩
  obtain ⟨r,rc,rp⟩ := partial_union (finite_join V) c good (by
    intro i a b p q
    obtain ⟨_,_,_,rfl⟩ := (g _).mp (pair_domain m q).1
    exact (j _ (pair_domain v p).1 (π₁_pair _ _ _)).elim)
  have z (i) (hi : V.mem i I) : V.mem (V.ordered i k) Z :=
    (g _).mpr ⟨read _ hi,_,hi,rfl⟩
  have t := z x ((join_iff _ _ _ _).mpr (.inr ((V.singleton_iff_mem _ _).mpr rfl)))
  refine ⟨_,_,rc,hk,rp.2.2 _ ?_,?_⟩
  · rw [← ((h _ t).resolve_right (fun e => e.1 rfl)).2]
    exact (m.2 _ t).2
  intro i hi ne
  have l := z i ((join_iff _ _ _ _).mpr (.inl hi))
  have e := ((h _ l).resolve_left (fun e => ne (ordered_inj (M:=V) e.1).1)).2
  apply rp.2.2
  rw [← e]
  exact (m.2 _ l).2

end System
end Glass
end
end IU1634.Native
