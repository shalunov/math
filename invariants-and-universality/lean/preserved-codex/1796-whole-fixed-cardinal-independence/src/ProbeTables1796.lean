import ProductRead1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {G H : GroupCode M} {s t q V W g S R n : M.obj}

def CoversProbe (M : ZFCModel.{0}) (A m e O ω K s V R : M.obj) :=
  ∃ U g, M.mem U s ∧ M.mem e U ∧ M.Map g A K ∧
    ∀ n l z c, M.mem n ω → M.Map l n A → RawWordValue M A m e O l n z →
      M.Map c n K → ReadAlong M l g c →
        (M.mem z U → M.mem c R) ∧ (M.mem c R → M.mem z V)

theorem dProbe (M : ZFCModel.{0}) (a m e o w k s v r : Nat) :
    M.D (fun u => CoversProbe M (u a) (u m) (u e) (u o) (u w) (u k) (u s) (u v) (u r)) := by
  unfold CoversProbe ReadAlong
  repeat first | apply dRawWordValue | apply D.atom | apply D.atPair | apply D.graph |
    apply D.both | apply D.imp | apply D.some | apply D.every

/-- One subset of finite label strings records the test simultaneously
    for every product length and every input row. -/
theorem probe_table (w : Rows M M.K S) (i : M.Map g H.carrier M.K) (inj : M.InjOn g H.carrier)
    (V : M.obj) :
    ∃ R, M.mem R (M.power S) ∧ ∀ n l z c, M.mem n M.omega → M.Map l n H.carrier →
      WordValue H l n z → M.Map c n M.K → ReadAlong M l g c → (M.mem c R ↔ M.mem z V) := by
  obtain ⟨R,p⟩ := M.cut S (push M.omega (push H.carrier (push H.mul (push H.id
    (push M.empty (push g (M.env V)))))))
    (fun u => ∃ n l z, M.mem n (u 1) ∧ M.Map l n (u 2) ∧
      RawWordValue M (u 2) (u 3) (u 4) (u 5) l n z ∧
      M.mem z (u 7) ∧ ReadAlong M l (u 6) (u 0) ∧
      (∀ j y, M.atPair (u 0) j y → M.mem j n))
    (by unfold ReadAlong
        repeat first | apply dRawWordValue | apply D.atom | apply D.atPair | apply D.graph |
          apply D.both | apply D.imp | apply D.some | apply D.every)
  change ∀ c, M.mem c R ↔ M.mem c S ∧ ∃ n l z, M.mem n M.omega ∧ M.Map l n H.carrier ∧
    RawWordValue M H.carrier H.mul H.id M.empty l n z ∧ M.mem z V ∧ ReadAlong M l g c ∧
      ∀ j y, M.atPair c j y → M.mem j n at p
  refine ⟨_,(M.laws.power_spec _ _).mpr (fun _ e => ((p _).mp e).1),?_⟩
  intro n l z c hn ml v mc u
  constructor
  · intro b
    obtain ⟨_,m,t,a,hm,mt,e,ha,r,k⟩ := (p _).mp b
    have nm : n = m := by
      apply M.laws.ext
      exact fun j => ⟨fun h => k _ _ (mc.2 _ h).2,fun h => (pair_domain mc
        (r _ _ _ (mt.2 _ h).2 (i.2 _ (mt.2 _ h).1).2)).1⟩
    subst m
    have eq := map_unique ml mt (fun _ hj => inj _ _ (ml.2 _ hj).1 (mt.2 _ hj).1
      (((along ml i mc).mp u _ hj).symm.trans ((along mt i mc).mp r _ hj)))
    subst t
    exact word_unique hn ml ((raw_word_value H hn ml).mp e) v ▸ ha
  exact fun h => (p _).mpr ⟨(w _).mpr ⟨_,hn,mc⟩,_,_,_,hn,ml,
    (raw_word_value H hn ml).mpr v,h,u,fun _ _ a => (pair_domain mc a).1⟩

theorem quotient_probe (w : Rows M M.K S) (f : Hom G H q)
    (j : M.AtMost H.carrier M.K) (u : M.mem W s) (e : M.mem G.id W)
    (low : ∀ x, M.mem x W → M.mem (M.app q x) t)
    (high : ∀ x, M.mem x G.carrier → M.mem (M.app q x) t → M.mem x V) :
    ∃ R, M.mem R (M.power S) ∧ CoversProbe M G.carrier G.mul G.id M.empty M.omega M.K s V R := by
  obtain ⟨i,mi,k⟩ := j
  obtain ⟨g,mg,b⟩ := precompose f.1 mi
  obtain ⟨T,hT,z⟩ := probe_table (H := H) w mi k t
  refine ⟨_,hT,W,g,u,e,mg,?_⟩
  intro n l x c hn ml r mc p
  have a := (raw_word_value G hn ml).mp r
  obtain ⟨m,mh,h,v⟩ := word_map f hn ml a
  have rd := z _ _ _ _ hn mh v mc ((along mh mi mc).mpr (fun j hj => by
    rw [(along ml mg mc).mp p _ hj,b _ (ml.2 _ hj).1,(along ml f.1 mh).mp h _ hj]))
  exact ⟨fun t => rd.mpr (low _ t),fun t => high _ (word_mem a) (rd.mp t)⟩

end IU1796.Lower
