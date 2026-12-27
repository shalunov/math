import IU11121RankUniform
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

variable (P : Data V V.omega x b c f g) (rank : Ranks V x b g l)
include P

theorem window (ma : V.Map a V.omega V.two) (hn : V.mem n V.omega) (hv : V.mem v V.two) :
    ∃ d, Positive V.toSets b g d ∧ ∀ r, V.mem r d → SameBelow V a r n ∧ V.atPair r n v := by
  have fs := omega_init (V.laws.infinity.1.2 n hn)
  obtain ⟨T,hT⟩ := V.relate (V.succ n) V.two (push n (push v (V.env a)))
    (fun z => (z 0 = z 2 ∧ z 1 = z 3) ∨ (z 0 ≠ z 2 ∧ V.atPair (z 4) (z 0) (z 1))) (by sets16410)
  obtain ⟨u,mu,e⟩ := select hT (by
    intro i hi
    by_cases eq : i = n
    · exact ⟨v,hv,.inl ⟨eq,rfl⟩⟩
    exact ⟨_,(ma.2 _ (fs.1 _ hi)).1,.inr ⟨eq,(ma.2 _ (fs.1 _ hi)).2⟩⟩)
  obtain ⟨d,hd,cy,_⟩ := cylinder P.alg fs mu
  obtain ⟨_,sp⟩ := V.map_space (V.succ n) V.two
  obtain ⟨hc,_,pos⟩ := cylinder_value P.alg.1 P.led fs mu cy sp
  refine ⟨d,⟨hd,by rwa [P.same hc]⟩,?_⟩
  intro r hr
  obtain ⟨rx,s⟩ := (cy _).mp hr
  have mr := (P.alg.1 _).mp rx
  refine ⟨(eq_below (V := V) ma mr hn).mpr ?_,?_⟩
  · intro i hi
    have h := (V.mem_succ _ _).mpr (.inl hi)
    rw [s _ h]
    exact map_at ma (((e _ h).resolve_left fun k => not_self V n ((show i = n from k.1) ▸ hi)).2)
  have h := (V.mem_succ n n).mpr (.inr rfl)
  have eq : V.app u n = v := ((e _ h).resolve_right fun k => k.1 rfl).2
  exact ((s n h).trans eq) ▸ (mr.2 _ hn).2

include rank

theorem rank_le_full (ha : V.mem a x) : V.sub (V.app l a) (V.app g x) := by
  obtain ⟨d,hd,_,eq⟩ := rank.2 _ ha
  rw [eq]
  exact P.mono hd P.alg.2.1.2.1 (P.sub hd)

theorem rank_strict (ha : Recurrent V a) (hd : V.mem d x) (lt : LexBit V a d) :
    V.app l a ≠ V.app l d := by
  intro eq
  have ax := (P.alg.1 _).mpr ha.1
  obtain ⟨n,hn,bef⟩ := lt
  obtain ⟨m,hm,mn,am⟩ := ha.2 _ _ ((Forcing.two_iff V.laws _).mpr (.inl rfl))
    (V.laws.infinity.1.2 _ hn)
  have sub : V.sub (V.succ n) m := by
    rcases V.omega_ord.2.2 m (V.succ n) hm (V.laws.infinity.1.2 _ hn) with e|h|h
    · rw [e]; exact fun _ h => h
    · exact (mn h).elim
    exact (ord_mem V.omega_ord hm).1 _ h
  obtain ⟨t,pos,spec⟩ := window P ha.1 hm ((Forcing.two_iff V.laws _).mpr (.inr rfl))
  apply pos.2
  apply rank_atomless P rank (rank_cut P rank ax) (rank_le_full P rank ax) pos.1
  intro r hr
  obtain ⟨same,one⟩ := spec _ hr
  have rx := P.sub pos.1 _ hr
  have l1 : LexBit V a r := ⟨m,hm,am ▸ (ha.1.2 _ hm).2,one,same⟩
  have l2 : LexBit V r d := ⟨n,hn,close_left bef (fun i hi => same _ (sub i hi))⟩
  exact sub_eq (V := V) (eq.symm ▸ rank_mono P rank rx hd l2) (rank_mono P rank ax rx l1)

theorem rank_injective (ha : Recurrent V a) (hd : Recurrent V d)
    (eq : V.app l a = V.app l d) : a = d := by
  rcases lex_cases ha.1 hd.1 with e|lt|lt
  · exact e
  · exact (rank_strict P rank ha ((P.alg.1 _).mpr hd.1) lt eq).elim
  exact (rank_strict P rank hd ((P.alg.1 _).mpr ha.1) lt eq.symm).elim

theorem rank_inside (ha : Recurrent V a) :
    Cut V.toSets (V.app l a) ∧ V.app l a ≠ V.empty ∧ LT V.toSets (V.app l a) (V.app g x) := by
  have ax := (P.alg.1 _).mpr ha.1
  refine ⟨rank_cut P rank ax,?_,rank_le_full P rank ax,?_⟩
  · intro eq
    obtain ⟨n,hn,_,e⟩ := ha.2 _ _ ((Forcing.two_iff V.laws _).mpr (.inr rfl)) V.laws.infinity.1.1
    obtain ⟨d,pos,h⟩ := window P ha.1 hn ((Forcing.two_iff V.laws _).mpr (.inl rfl))
    obtain ⟨s,hs,lo,es⟩ := rank.2 _ ax
    apply pos.2
    apply empty_bound (V := V)
    rw [← eq,es]
    apply P.mono pos.1 hs
    intro r hr
    obtain ⟨q,t⟩ := h _ hr
    exact (lo _).mpr ⟨P.sub pos.1 _ hr,n,hn,t,e ▸ (ha.1.2 _ hn).2,fun i hi y => (q i hi y).symm⟩
  intro eq
  obtain ⟨n,hn,_,e⟩ := ha.2 _ _ ((Forcing.two_iff V.laws _).mpr (.inl rfl)) V.laws.infinity.1.1
  obtain ⟨d,pos,h⟩ := window P ha.1 hn ((Forcing.two_iff V.laws _).mpr (.inr rfl))
  apply pos.2
  apply rank_atomless P rank (rank_cut P rank ax) (rank_le_full P rank ax) pos.1
  intro r hr
  obtain ⟨q,t⟩ := h _ hr
  have rx := P.sub pos.1 _ hr
  apply sub_eq (V := V)
  · rw [eq]; exact rank_le_full P rank rx
  exact rank_mono P rank ax rx ⟨n,hn,e ▸ (ha.1.2 _ hn).2,t,q⟩

end
end IU11121.ProductSpace
