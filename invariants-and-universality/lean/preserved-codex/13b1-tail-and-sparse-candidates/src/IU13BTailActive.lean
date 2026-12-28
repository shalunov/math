import IU13BTailSlot

namespace IU13B1.Tail
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g)) (z₀ : Generic (tripleOrder A₀) (s₀.active g A₀))


theorem graph_iff (m : Mounted s₀ X Y U H) (i : V.mem a d) (d₀ : V.mem d V.omegaTwo)
    (t : Cut V P d J)
    {O : IU11121.Forcing.Order (s₀.world g).toSets} (N : Presentation O)
    (h : Generic O (projected (checkInclusion s₀.site (s₀.before g)) (segment V G J)))
    {f : (s₀.world g).obj}
    (f₀ : GraphName N ((checkInclusion s₀.site (s₀.before g)).j a)
      (filterObj s₀.site (s₀.before g)) ((checkInclusion s₀.site (s₀.before g)).j R) f)
    (x y : (s₀.world g).obj) (hx : real (s₀.world g) x) (hy : real (s₀.world g) y) :
    let b := factor_first z₀
    (extension N h).atPair (h.name f) (check N h x) (check N h y) ↔
      (Ext b).atPair (IU13B2.Dyadic.F b) (ck b x) (ck b y) := by
  intro b
  obtain ⟨_,_,_,tab,_⟩ := m.evaluated g A₀
  have o := ord_mem V.laws.omegaTwo_spec.1.1 d₀
  have sub : V.sub (V.succ a) d := fun x hx =>
    ((V.mem_succ _ _).mp hx).elim (o.1 _ i _) (fun q => q.symm ▸ i)
  rw [f₀ h _ _ hx hy,f_bit]
  constructor
  · rintro ⟨_,⟨r,b₀,rfl⟩,k⟩
    obtain ⟨l,v,p,c,j,f',w⟩ := (slot_iff s₀ g r x y).mp k
    have active := s₀.active_name g A₀ tab (p := r) ⟨b₀.1,l⟩ j
    rw [f'] at active
    exact ⟨_,projects z₀ active,w⟩
  rintro ⟨p,⟨q,⟨c,r,h',v,j,l⟩,u⟩,w⟩
  obtain ⟨p₀,c₀,_,_,_,f'⟩ := (show Triple A₀ ((s₀.before g).name v) from l.1)
  rw [f'] at l
  have i₀ := (first_of_step l).trans u
  exact ⟨_,⟨r,⟨h'.1,cut_inside s₀.right t sub _ h'.2⟩,rfl⟩,
    (slot_iff s₀ g r x y).mpr ⟨h'.2,v,p₀,c₀,j,f',i₀.2.2 _ w⟩⟩

end IU13B1.Tail
