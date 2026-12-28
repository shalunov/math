import NativePowers1634

/-! Internally choose injections of the closed initial segments of a
successor cardinal into its predecessor, including the endpoint. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
open IU1634.Syntax.LMSW
noncomputable section
namespace Face
variable {V : ZFCModel.{0}} {K k m F H A B T U x y z w a b c d : V.obj}

def Within (V : ZFCModel.{0}) (a x : V.obj) := V.mem x (V.succ a)

theorem within_sub (o : V.Ordinal K) (ha : V.mem a K) : V.sub (V.succ a) K := by
  intro i hi
  rcases (V.mem_succ _ _).mp hi with l|rfl
  · exact o.1 _ ha _ l
  exact ha

theorem within_bound (i : V.InfiniteCard k) (n : V.Next k K) (ha : V.mem a K) :
    V.AtMost (V.succ a) k := by
  have le := join_bound i (next_low n ha) (finite_low (V.finite_single a) i)
  apply IU16410.ZFCModel.trans (sub_bound ?_) le
  intro x hx
  rw [join_iff,V.singleton_iff_mem]
  exact (V.mem_succ _ _).mp hx

def rankAt (V : ZFCModel.{0}) (F a x : V.obj) := V.ev (V.ev F a) x

def Ranks (V : ZFCModel.{0}) (k K F : V.obj) :=
  ∀ a, V.mem a K →
    V.Map (V.ev F a) (V.succ a) k ∧
    ∀ i j, Within V a i → Within V a j → rankAt V F a i = rankAt V F a j → i = j

theorem Ranks.mem (s : Ranks V k K F) (ha : V.mem a K) (h : Within V a x) :
    V.mem (rankAt V F a x) k := ev_mem (s _ ha).1 h

theorem ranks (i : V.InfiniteCard k) (n : V.Next k K) : ∃ F, Ranks V k K F := by
  obtain ⟨W,w⟩ := V.cartesian K k
  obtain ⟨R,r⟩ := V.defineRel K (V.power W) (fun a f => V.Map f (V.succ a) k ∧
    ∀ x y, V.mem x (V.succ a) → V.mem y (V.succ a) → V.ev f x = V.ev f y → x = y)
    ((DP.graph (DF.here _) (DF.here _).up.succ (DF.const _ k)).both
      (DP.inj (DF.here _) (DF.here _).up.succ))
  obtain ⟨F,m,e⟩ := select r (by
    intro a ha
    obtain ⟨f,fm,j⟩ := within_bound i n ha
    refine ⟨f,(V.laws.power_spec _ _).mpr ?_,fm,fun _ _ h g => ev_inj fm j h g⟩
    intro t ht
    obtain ⟨x,hx,rfl⟩ := fm.1 _ ht
    exact (w _).mpr ⟨_,_,within_sub n.1.1 ha _ hx,(fm.2 _ hx).1,rfl⟩)
  refine ⟨F,fun a ha => ?_⟩
  unfold rankAt Within
  rw [ev_map m ha]
  exact e a ha

theorem Within.trans (p : Within V a x) (o : V.Ordinal K) (h : V.mem a K) (q : Within V x y) :
    Within V a y := by
  rcases (V.mem_succ _ _).mp p with t|rfl
  · rcases (V.mem_succ _ _).mp q with s|rfl
    · exact (V.mem_succ _ _).mpr (.inl (o.2.1 _ h _ t _ s))
    exact p
  exact q

theorem larger (o : V.Ordinal K) (u : V.mem x K) (v : V.mem y K) :
    Within V x y ∨ Within V y x := by
  rcases o.2.2 _ _ u v with rfl|l|l
  · exact .inl ((V.mem_succ _ _).mpr (.inr rfl))
  · exact .inr ((V.mem_succ _ _).mpr (.inl l))
  exact .inl ((V.mem_succ _ _).mpr (.inl l))

theorem max3 (o : V.Ordinal K) (u : V.mem x K) (v : V.mem y K) (t : V.mem z K) :
    Within V x y ∧ Within V x z ∨ Within V y x ∧ Within V y z ∨ Within V z x ∧ Within V z y := by
  rcases larger o u v with p|p
  · rcases larger o u t with q|q
    · exact .inl ⟨p,q⟩
    exact .inr (.inr ⟨q,q.trans o t p⟩)
  rcases larger o v t with q|q
  · exact .inr (.inl ⟨p,q⟩)
  exact .inr (.inr ⟨q.trans o t p,q⟩)

theorem max4 (o : V.Ordinal K) (u : V.mem x K) (v : V.mem y K) (t : V.mem z K) (r : V.mem w K) :
    Within V x y ∧ Within V x z ∧ Within V x w ∨ Within V y x ∧ Within V y z ∧ Within V y w ∨
    Within V z x ∧ Within V z y ∧ Within V z w ∨ Within V w x ∧ Within V w y ∧ Within V w z := by
  rcases max3 o u v t with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
  · rcases larger o u r with k|k
    · exact .inl ⟨e,f,k⟩
    exact .inr (.inr (.inr ⟨k,k.trans o r e,k.trans o r f⟩))
  · rcases larger o v r with k|k
    · exact .inr (.inl ⟨e,f,k⟩)
    exact .inr (.inr (.inr ⟨k.trans o r e,k,k.trans o r f⟩))
  rcases larger o t r with k|k
  · exact .inr (.inr (.inl ⟨e,f,k⟩))
  exact .inr (.inr (.inr ⟨k.trans o r e,k.trans o r f,k⟩))
end Face
end
end IU1634.Native
