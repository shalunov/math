import B2RankHorizontal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}


open IU13B1.Large
variable {κ : V.obj}
variable (h : Inaccessible V κ) (v : levels V κ H)
local notation "W₁" => rankModel h v

open IU13B1.NativeProjection IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
include h

theorem unbounded_good_range {J : V.obj} (r : V.sub J κ) (s : V.AtMost κ J) :
    ∀ b, V.mem b κ → ∃ i, V.mem i J ∧ V.mem b i := by
  intro b l
  by_contra n
  obtain ⟨g,m,t⟩ := s
  apply smaller h.1 (inaccessible_succ_mem h l)
  refine ⟨g,⟨m.1,?_⟩,t⟩
  intro i a
  obtain ⟨z,u⟩ := m.2 _ a
  refine ⟨(V.mem_succ _ _).mpr ?_,u⟩
  rcases h.1.1.2.2 _ _ (r _ z) l with p|p|p
  · exact .inr p
  · exact .inl p
  exact (n ⟨_,z,p⟩).elim

theorem large_final_part {J : V.obj} (r : V.sub J κ) (s : V.AtMost κ J)
    (b : V.mem B κ) :
    ∃ I, V.sub I J ∧ (∀ i, V.mem i I → V.mem B i) ∧ V.AtMost κ I := by
  obtain ⟨I,q⟩ := V.cut J (V.env B) (fun u => V.mem (u 1) (u 0)) (by sets16410)
  change ∀ x, V.mem x I ↔ V.mem x J ∧ V.mem B x at q
  have high : ∀ j, V.mem j κ → ∃ i, V.mem i I ∧ V.mem j i := by
    intro j l
    rcases V.ord_compare (ord_mem h.1.1 b) (ord_mem h.1.1 l) with a|a
    · obtain ⟨i,y,m⟩ := unbounded_good_range h r s _ b
      have w := (V.ord_compare (ord_mem h.1.1 l) (ord_mem h.1.1 (r _ y))).resolve_left
        (fun z => not_self (a _ (z _ m)))
      exact ⟨_,(q _).mpr ⟨y,m⟩,w⟩
    obtain ⟨i,y,m⟩ := unbounded_good_range h r s _ l
    exact ⟨_,(q _).mpr ⟨y,h.1.1.2.1 _ (r _ y) _ m _ a⟩,m⟩
  have u : V.sub I κ := fun _ x => r _ ((q _).mp x).1
  obtain ⟨D,c,o,m,t,l,_⟩ := ordinal_suborder h.1.1 u
  obtain ⟨_,z⟩ := V.relate D I (V.env c) (fun a => V.atPair (a 2) (a 1) (a 0)) (by sets16410)
  obtain ⟨g,w,f⟩ := select z (by
    intro x v
    obtain ⟨i,a,rfl⟩ := t _ v
    exact ⟨_,a,(m.2 _ a).2⟩)
  have e (i) (a : V.mem i D) : V.app c (V.app g i) = i := map_at m (f _ a)
  have p : V.sub κ D := by
    apply (V.ord_compare o h.1.1).resolve_right
    intro d
    refine h.2.2.1.2.2 D d ⟨g,⟨w.1,fun _ a => ⟨u _ (w.2 _ a).1,(w.2 _ a).2⟩⟩,?_⟩
    intro j a
    obtain ⟨i,b',y⟩ := high j a
    have k := (m.2 _ b').1
    have eq := l _ _ (w.2 _ k).1 b' (e _ k)
    exact ⟨_,k,.inr (eq.symm ▸ y)⟩
  obtain ⟨v',m',t'⟩ := restrict_map w p
  refine ⟨I,fun _ a => ((q _).mp a).1,fun _ a => ((q _).mp a).2,v',m',?_⟩
  have rev (i) (a : V.mem i κ) : V.app c (V.app v' i) = i := by
    rw [←map_at w (show V.atPair g i (V.app v' i) from t' _ (m'.2 _ a).2)]
    exact e _ (p _ a)
  intro i j a a' eq
  exact (rev _ a).symm.trans ((congrArg (V.app c) eq).trans (rev _ a'))

end IU13B2.Dyadic.InternalTree.Loom
