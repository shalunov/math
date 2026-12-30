import IU13BNativeRule5DcpBank

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- Neeman 3.4, the set operation after the two defining tests.
Lq is already the language at the shorter arity. Each code p is
tested through its relativization in the upper truth row T. -/
def MinusCut (V : ZFCModel.{0}) (Lq Relativize T M : V.obj) : Prop :=
  ∀ p, V.mem p M ↔ V.mem p Lq ∧ ∃ r, V.atPair Relativize p r ∧ V.mem r T

theorem minus_cut (V : ZFCModel.{0}) (Lq Relativize T : V.obj) :
    ∃ M, MinusCut V Lq Relativize T M := by
  obtain ⟨M,cut⟩ := V.cut Lq (push Relativize (V.env T))
    (fun s => ∃ r, V.atPair (s 1) (s 0) r ∧ V.mem r (s 2)) (by sets16410)
  exact ⟨M,cut⟩

/-- The registration hypothesis is the semantic input. It must come
from interpreting the relativized codes in the upper Tarski table.
Functionality identifies each witness of the cut with the registered
code. Both truth rows use the very same language Lq. -/
theorem minus_cut_eq_lower
    {Lq Relativize T M C S₁ h S₀ a : V.obj}
    (cut : MinusCut V Lq Relativize T M)
    (rm : V.Map Relativize Lq Lq)
    (upper : ∀ p, V.mem p T ↔ V.mem p Lq ∧ V.atPair S₁ p h)
    (lower : ∀ p, V.mem p C ↔ V.mem p Lq ∧ V.atPair S₀ p a)
    (registration : ∀ p, V.mem p Lq → ∃ r, V.mem r Lq ∧
      V.atPair Relativize p r ∧ (V.atPair S₁ r h ↔ V.atPair S₀ p a)) :
    M = C := by
  apply V.laws.ext
  intro p
  rw [cut p,lower p]
  refine and_congr_right fun pl => ?_
  obtain ⟨r,rl,pr,truth⟩ := registration p pl
  constructor
  · rintro ⟨s,ps,st⟩
    have eq : s = r := (map_at rm ps).symm.trans (map_at rm pr)
    subst s
    exact truth.mp ((upper r).mp st).2
  · exact fun hp => ⟨r,pr,(upper r).mpr ⟨rl,truth.mpr hp⟩⟩

theorem minus_eq_lower
    {Lq Relativize T C S₁ h S₀ a : V.obj}
    (rm : V.Map Relativize Lq Lq)
    (upper : ∀ p, V.mem p T ↔ V.mem p Lq ∧ V.atPair S₁ p h)
    (lower : ∀ p, V.mem p C ↔ V.mem p Lq ∧ V.atPair S₀ p a)
    (registration : ∀ p, V.mem p Lq → ∃ r, V.mem r Lq ∧
      V.atPair Relativize p r ∧ (V.atPair S₁ r h ↔ V.atPair S₀ p a)) :
    ∃ M, MinusCut V Lq Relativize T M ∧ M = C := by
  obtain ⟨M,cut⟩ := minus_cut V Lq Relativize T
  exact ⟨M,cut,minus_cut_eq_lower cut rm upper lower registration⟩

/-- The selected upper dcp payload contains both tests defining minus.
The payload is read from D at u and then from P at the resulting z.
Only after taking that row do we apply the relativization operation. -/
theorem minus_selected_dcp
    {Tokens δ Codes Dom Arity Payload Free Largest Inside Inacc Stretch Elastic
      u τ q B Bq L Lq Relativize C S₁ h S₀ a : V.obj}
    (tables : Rule5DcpTables V Tokens δ Codes Dom Arity Payload Free
      Largest Inside Inacc Stretch Elastic)
    (dm : V.Map Dom Tokens δ) (am : V.Map Arity Tokens V.omega)
    (ut : V.mem u Tokens) (ud : V.atPair Dom u τ)
    (qw : V.mem q V.omega) (ua : V.atPair Arity u (V.succ q))
    (full : ∀ p, V.mem p (V.app Payload u) ↔ V.mem p (V.app B τ) ∧
      Rule5FreeInPrefix V Free p (V.succ q))
    (part : ∀ p, V.mem p (V.app Bq τ) ↔ V.mem p (V.app B τ) ∧ Rule5FreeInPrefix V Free p q)
    (lang : ∀ p, V.mem p Lq ↔ V.mem p L ∧ Rule5FreeInPrefix V Free p q)
    (truth : ∀ p, V.mem p (V.app B τ) ↔ V.mem p L ∧ V.atPair S₁ p h)
    (largest : Rule5RegisteredTest V Free q L S₁ h Largest)
    (inside : Rule5RegisteredTest V Free q L S₁ h Inside)
    (rm : V.Map Relativize Lq Lq)
    (lower : ∀ p, V.mem p C ↔ V.mem p Lq ∧ V.atPair S₀ p a)
    (registration : ∀ p, V.mem p Lq → ∃ r, V.mem r Lq ∧
      V.atPair Relativize p r ∧ (V.atPair S₁ r h ↔ V.atPair S₀ p a)) :
    ∃ Short D R A P z M, V.Map D Tokens Short ∧ V.Map R Short δ ∧
      V.Map A Short V.omega ∧ V.Map P Short (V.power Codes) ∧
      V.mem z Short ∧ V.atPair D u z ∧ V.atPair R z τ ∧ V.atPair A z q ∧
      V.atPair P z (V.app Bq τ) ∧
      (∃ p, V.atPair Largest q p ∧ V.mem p (V.app P z)) ∧
      (∃ p, V.atPair Inside q p ∧ V.mem p (V.app P z)) ∧
      MinusCut V Lq Relativize (V.app P z) M ∧ M = C := by
  obtain ⟨Short,D,R,A,P,_,z,d,r,b,m,_,_,zs,dz,rz,az,pz,_⟩ :=
    dcp_selected_row tables dm am ut ud qw ua full part
  have upper (p) : V.mem p (V.app P z) ↔ V.mem p Lq ∧ V.atPair S₁ p h := by
    rw [map_at m pz,part p,truth p,lang p]
    exact ⟨fun ⟨⟨l,t⟩,f⟩ => ⟨⟨l,f⟩,t⟩,fun ⟨⟨l,f⟩,t⟩ => ⟨⟨l,t⟩,f⟩⟩
  have test {G} (read : Rule5RegisteredTest V Free q L S₁ h G) :
      ∃ p, V.atPair G q p ∧ V.mem p (V.app P z) := by
    obtain ⟨p,reg,pl,pf,ps⟩ := read
    exact ⟨p,reg,(upper p).mpr ⟨(lang p).mpr ⟨pl,pf⟩,ps⟩⟩
  obtain ⟨M,cut,eq⟩ := minus_eq_lower rm upper lower registration
  exact ⟨Short,D,R,A,P,z,M,d,r,b,m,zs,dz,rz,az,pz,test largest,test inside,cut,eq⟩

/-- Gather the literal preimage cuts into one internal lower bank,
using the relativization map at each language index. No semantic
condition is needed to construct this graph. -/
theorem minus_bank
    {I Codes Lq T Relativize Maps : V.obj}
    (lm : V.Map Lq I (V.power Codes)) (tm : V.Map T I (V.power Codes))
    (rm : V.Map Relativize I Maps) :
    ∃ B, V.Map B I (V.power Codes) ∧ ∀ i, V.mem i I →
      MinusCut V (V.app Lq i) (V.app Relativize i) (V.app T i) (V.app B i) := by
  obtain ⟨B,r⟩ := V.relate I (V.power Codes) (push Lq (push T (V.env Relativize)))
    (fun s => ∃ L U R, V.atPair (s 2) (s 0) L ∧ V.atPair (s 3) (s 0) U ∧
      V.atPair (s 4) (s 0) R ∧ MinusCut V L R U (s 1)) (by unfold MinusCut; sets16410)
  change V.Rel I (V.power Codes) B (fun i b => ∃ L U R, V.atPair Lq i L ∧
    V.atPair T i U ∧ V.atPair Relativize i R ∧ MinusCut V L R U b) at r
  obtain ⟨bm,read⟩ := r.map (by
    intro i ii
    obtain ⟨M,cut⟩ := minus_cut V (V.app Lq i) (V.app Relativize i) (V.app T i)
    have mc : V.mem M (V.power Codes) := (V.laws.power_spec _ _).mpr
      (fun p pm => (V.laws.power_spec _ _).mp (lm.2 _ ii).1 _ ((cut p).mp pm).1)
    refine ⟨M,mc,⟨_,_,_,(lm.2 _ ii).2,(tm.2 _ ii).2,(rm.2 _ ii).2,cut⟩,?_⟩
    rintro b _ ⟨L,U,R,il,iu,ir,h⟩
    rw [← map_at lm il,← map_at tm iu,← map_at rm ir] at h
    exact V.laws.ext _ _ fun p => (h p).trans (cut p).symm)
  refine ⟨B,bm,?_⟩
  intro i ii
  obtain ⟨L,U,R,il,iu,ir,h⟩ := read _ ii
  rw [← map_at lm il,← map_at tm iu,← map_at rm ir] at h
  exact h

/-- Identify the entire coded bank, not only a selected positive
entry, with the truth bank at the lower assignment. -/
theorem minus_bank_eq_lower
    {I Codes Lq T Relativize Maps C S₁ h S₀ a : V.obj}
    (lm : V.Map Lq I (V.power Codes)) (tm : V.Map T I (V.power Codes))
    (rm : V.Map Relativize I Maps) (cm : V.Map C I (V.power Codes))
    (code : ∀ i, V.mem i I → V.Map (V.app Relativize i) (V.app Lq i) (V.app Lq i))
    (upper : ∀ i, V.mem i I → ∀ p, V.mem p (V.app T i) ↔ V.mem p (V.app Lq i) ∧ V.atPair S₁ p h)
    (lower : ∀ i, V.mem i I → ∀ p, V.mem p (V.app C i) ↔ V.mem p (V.app Lq i) ∧ V.atPair S₀ p a)
    (registration : ∀ i, V.mem i I → ∀ p, V.mem p (V.app Lq i) →
      ∃ r, V.mem r (V.app Lq i) ∧ V.atPair (V.app Relativize i) p r ∧
        (V.atPair S₁ r h ↔ V.atPair S₀ p a)) :
    ∃ B, V.Map B I (V.power Codes) ∧
      (∀ i, V.mem i I → MinusCut V (V.app Lq i) (V.app Relativize i) (V.app T i) (V.app B i)) ∧
      B = C := by
  obtain ⟨B,bm,cut⟩ := minus_bank lm tm rm
  have eq (i) (ii : V.mem i I) : V.app B i = V.app C i :=
    minus_cut_eq_lower (cut _ ii) (code _ ii) (upper _ ii) (lower _ ii) (registration _ ii)
  refine ⟨B,bm,cut,V.laws.ext _ _ ?_⟩
  intro z
  constructor
  · intro zb
    obtain ⟨i,ii,rfl⟩ := bm.1 _ zb
    rw [eq _ ii]
    exact (cm.2 _ ii).2
  · intro zc
    obtain ⟨i,ii,rfl⟩ := cm.1 _ zc
    rw [← eq _ ii]
    exact (bm.2 _ ii).2

end IU13B1.RankClock.Rule5
