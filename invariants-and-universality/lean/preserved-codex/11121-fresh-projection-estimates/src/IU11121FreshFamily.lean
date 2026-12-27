import IU11121FreshEstimate
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive.Fresh

noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

structure Prefixes (V : ZFCModel.{0}) (L : V.obj) : Prop where
  small : V.AtMost L V.omega
  inside : ∀ u, V.mem u L → V.sub u V.omega
  down : ∀ n, V.mem n V.omega → ∀ u, V.sub u n → V.mem u L

def Bounded (V : ZFCModel.{0}) (L μ U A q : V.obj) (H : V.obj → Prop) : Prop :=
  ∀ u, V.mem u L → (∀ i, V.mem i u → H (V.app U i)) → Cheap V μ A u q

def Selected (V : ZFCModel.{0}) (U A : V.obj) (H : V.obj → Prop) : Prop :=
  ∃ i, V.mem i V.omega ∧ H (V.app U i) ∧ H (V.app A i)

def Envelope (V : ZFCModel.{0}) (x b L μ U A q D : V.obj) : Prop :=
  ∃ E, V.mem E b ∧ Guard V x L μ U A q E ∧ Window V V.omega U A E D

theorem envelope (sig : Sigma V.toSets x b) (pref : Prefixes V L)
    (mU : V.Map U V.omega b) (mA : V.Map A V.omega b) (μ q : V.obj) :
    ∃ D, V.mem D b ∧ Envelope V x b L μ U A q D := by
  obtain ⟨E,he,ge,_⟩ := guard_event sig pref.small pref.inside mU μ A q
  obtain ⟨D,hD,wD⟩ := window_event sig he mU mA (fun _ h => h)
  exact ⟨D,hD,E,he,ge,wD⟩

theorem Envelope.read {H : V.obj → Prop} (env : Envelope V x b L μ U A q D)
    (sig : Sigma V.toSets x b) (pref : Prefixes V L) (rd : Reader V x b H)
    (mU : V.Map U V.omega b) (mA : V.Map A V.omega b) (hD : V.mem D b)
    (safe : Bounded V L μ U A q H) (hit : Selected V U A H) : H D := by
  obtain ⟨E,he,ge,wD⟩ := env
  obtain ⟨e,_,g,read⟩ := guard_event sig pref.small pref.inside mU μ A q
  have eq := V.laws.ext e E (fun z => (g z).trans (ge z).symm)
  exact window_hit rd sig he mU mA hD wD (eq ▸ read H rd safe) hit

theorem Envelope.compare (env : Envelope V x b L μ U A q D)
    (pr : Probability V.toSets x b μ) (mono : Mono V b μ) (plus : Plus V)
    (pref : Prefixes V L) (mU : V.Map U V.omega b) (mA : V.Map A V.omega b)
    (hD : V.mem D b) (hr : V.mem r b) (hb : V.mem B b)
    (law : LocalBound V x b μ U A B L q r) :
    Compare V μ B D r := by
  obtain ⟨E,he,ge,wD⟩ := env
  exact estimate pr mono plus mU mA hr hb pref.down he ge hD wD law

theorem family (pr : Probability V.toSets x b μ) (pref : Prefixes V L)
    (mU : V.Map U J X) (mA : V.Map A J Y) (mr : V.Map r J b)
    (hU : ∀ j, V.mem j J → V.Map (V.app U j) V.omega b)
    (hA : ∀ j, V.mem j J → V.Map (V.app A j) V.omega b) :
    ∃ D, V.Map D J b ∧ ∀ j, V.mem j J →
      Envelope V x b L μ (V.app U j) (V.app A j) (V.app μ (V.app r j)) (V.app D j) := by
  obtain ⟨_,mμ⟩ := pr.2.1
  obtain ⟨t,ht⟩ := V.relate J b
    (push U (push A (push r (push μ (push x (push b (push L (V.env V.omega))))))))
    (fun z => ∃ u a s q, V.atPair (z 2) (z 0) u ∧ V.atPair (z 3) (z 0) a ∧
      V.atPair (z 4) (z 0) s ∧ V.atPair (z 5) s q ∧
      ∃ E, V.mem E (z 7) ∧ Guard V (z 6) (z 8) (z 5) u a q E ∧ Window V (z 9) u a E (z 1))
    (by unfold Guard Cheap Cup Window; sets16410)
  change V.Rel J b t (fun j d => ∃ u a s q, V.atPair U j u ∧ V.atPair A j a ∧
    V.atPair r j s ∧ V.atPair μ s q ∧ Envelope V x b L μ u a q d) at ht
  obtain ⟨D,mD,ev⟩ := select ht (by
    intro j hj
    obtain ⟨d,hd,env⟩ := envelope pr.1 pref (hU j hj) (hA j hj) μ (V.app μ (V.app r j))
    exact ⟨d,hd,_,_,_,_,(mU.2 _ hj).2,(mA.2 _ hj).2,(mr.2 _ hj).2,
      (mμ.2 _ (mr.2 _ hj).1).2,env⟩)
  refine ⟨D,mD,fun j hj => ?_⟩
  obtain ⟨u,a,s,q,pu,pa,ps,pq,e⟩ := ev j hj
  rw [map_at mU pu,map_at mA pa,map_at mr ps,map_at mμ pq]
  exact e

end
end IU11121.Spectra.Recursive.Fresh
