import IU11121Array
/-! Cardinal bookkeeping entirely inside the membership model.
The index set can be any subset of the infinite cardinal. -/
set_option maxHeartbeats 5000000
open IU16410 IU16410.ZFCModel
namespace IU11121.Extension
variable {V : ZFCModel.{0}} {j x k i f a b r u y ν : V.obj}

theorem union_bound {I F : V.obj} (hk : V.InfiniteCard k) (sI : V.sub I k)
    (fam : V.Map F I (V.power j))
    (small : ∀ i, V.mem i I → V.AtMost (V.app F i) k) :
    ∃ t, V.sub t j ∧ V.AtMost t k ∧ ∀ i, V.mem i I → V.sub (V.app F i) t := by
  obtain ⟨P,prod⟩ := V.cartesian j k
  have sub (i) (hi : V.mem i I) := (V.laws.power_spec j _).mp (fam.2 i hi).1
  obtain ⟨R,hr⟩ := V.relate I (V.power P) (push F (V.env k))
    (fun s => ∃ B, V.atPair (s 2) (s 0) B ∧
      V.Map (s 1) B (s 3) ∧ V.InjOn (s 1) B) (by sets16410)
  obtain ⟨H,hH,sel⟩ := select hr (by
    intro z hz
    obtain ⟨g,hg,inj⟩ := small z hz
    refine ⟨g,(V.laws.power_spec _ _).mpr ?_,_,(fam.2 z hz).2,hg,inj⟩
    intro t ht
    obtain ⟨w,hw,e⟩ := hg.1 _ ht
    exact (prod t).mpr ⟨_,_,sub z hz w hw,(hg.2 _ hw).1,e⟩)
  have maps (z) (hz : V.mem z I) :
      V.Map (V.app H z) (V.app F z) k ∧ V.InjOn (V.app H z) (V.app F z) := by
    obtain ⟨B,e,m⟩ := sel z hz
    exact (map_at fam e).symm ▸ m
  obtain ⟨T,ht⟩ := V.cut j (push F (V.env I))
    (fun s => ∃ i b, V.mem i (s 2) ∧ V.atPair (s 1) i b ∧ V.mem (s 0) b) (by int16410)
  have read (w) : V.mem w T ↔ ∃ z, V.mem z I ∧ V.mem w (V.app F z) := by
    constructor
    · intro h
      obtain ⟨_,z,b,hz,e,hw⟩ := (ht _).mp h
      exact ⟨z,hz,(map_at fam e).symm ▸ hw⟩
    · rintro ⟨z,hz,hw⟩
      exact (ht w).mpr ⟨sub _ hz _ hw,z,_,hz,(fam.2 _ hz).2,hw⟩
  obtain ⟨W,hw⟩ := V.cartesian k k
  obtain ⟨S,hS⟩ := V.relate T W (V.env H)
    (fun s => ∃ z g m, V.atPair (s 2) z g ∧ V.atPair g (s 0) m ∧
      s 1 = V.ordered z m) (by int16410)
  obtain ⟨d,hd,ed⟩ := select hS (by
    intro w h
    obtain ⟨z,hz,e⟩ := (read _).mp h
    have val := ((maps z hz).1.2 _ e)
    exact ⟨_,(hw _).mpr ⟨_,_,sI z hz,val.1,rfl⟩,_,_,_,(hH.2 z hz).2,val.2,rfl⟩)
  refine ⟨T,fun w h => ((ht w).mp h).1,ZFCModel.trans (M := V) ⟨d,hd,?_⟩
    (square (M := V) hk hw),fun z hz w h => (read w).mpr ⟨z,hz,h⟩⟩
  intro x y hx hy e
  obtain ⟨z,g,m,eg,gx,ex⟩ := ed x hx
  obtain ⟨z',g',m',eg',gy,ey⟩ := ed y hy
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (ex.symm.trans (e.trans ey))
  have hz := (pair_domain hH eg).1
  have h := maps _ hz
  rw [← map_at hH eg] at gx
  rw [← map_at hH eg'] at gy
  exact h.2 x y (pair_domain h.1 gx).1 (pair_domain h.1 gy).1
    ((map_at h.1 gx).trans (map_at h.1 gy).symm)

theorem double_bound (hk : V.InfiniteCard k)
    (ha : V.sub a j) (hb : V.sub b j) (sa : V.AtMost a k) (sb : V.AtMost b k) :
    ∃ t, V.sub t j ∧ V.AtMost t k ∧ V.sub a t ∧ V.sub b t := by
  have z : V.mem V.empty V.two := (Forcing.two_iff V.laws _).mpr (.inl rfl)
  have o : V.mem V.one V.two := (Forcing.two_iff V.laws _).mpr (.inr rfl)
  have tw : V.mem V.two V.omega :=
    V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  have tk : V.sub V.two k := by
    rcases hk.2 with rfl|h
    · exact V.omega_ord.1 _ tw
    · exact fun t ht => hk.1.1.1 _ h t (V.omega_ord.1 _ tw _ ht)
  obtain ⟨r,hr⟩ := V.relate V.two (V.power j)
    (push V.empty (push a (V.env b))) (fun s =>
      (s 0 = s 2 ∧ s 1 = s 3) ∨ (¬ s 0 = s 2 ∧ s 1 = s 4)) (by int16410)
  obtain ⟨F,m,e⟩ := select hr (by
    intro i _
    by_cases h : i = V.empty
    · exact ⟨a,(V.laws.power_spec _ _).mpr ha,.inl ⟨h,rfl⟩⟩
    · exact ⟨b,(V.laws.power_spec _ _).mpr hb,.inr ⟨h,rfl⟩⟩)
  obtain ⟨t,u,v,h⟩ := union_bound (V := V) hk tk m (by
    intro i hi
    rcases e i hi with ⟨_,eq⟩|⟨_,eq⟩
    · change V.app F i = a at eq
      exact eq.symm ▸ sa
    · change V.app F i = b at eq
      exact eq.symm ▸ sb)
  have ea : V.app F V.empty = a := ((e _ z).resolve_right (fun t => t.1 rfl)).2
  have eb : V.app F V.one = b := ((e _ o).resolve_left (fun t => Forcing.one_ne V.laws t.1)).2
  exact ⟨t,u,v,ea ▸ h _ z,eb ▸ h _ o⟩

end IU11121.Extension
