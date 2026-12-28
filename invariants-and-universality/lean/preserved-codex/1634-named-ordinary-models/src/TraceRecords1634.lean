import TraceTruth1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P R : InternalForcing M} {V f r τ n m t q d a : ZFSet.{u}}
    (w : IsPair P V f r R) (h : Above P R) {G : Set R.Conditions}

def BoundedRecord (M d n : ZFSet.{u}) :=
  RecordParts M d (fun _ i j => Bound M i n ∧ Bound M j n)

def RealizedRecord (P : InternalForcing M) {R : InternalForcing M} (G : Set R.Conditions)
    (d : ZFSet.{u}) := ∃ q, RecordOccurs P G q ∧ RecordLe M q d

include w in
theorem record_down {x y : R.Conditions} {p s} (l : R.le y x)
    (e : x.val = pair p q) (a : y.val = pair s d) : RecordLe M d q := by
  obtain ⟨_,_,_,_,_,_,_,_,eq,eq',_,k⟩ := (w.order _ _).mp l
  exact (pair_inj.mp (eq.symm.trans a)).2 ▸ (pair_inj.mp (eq'.symm.trans e)).2 ▸ k

include B w h in
theorem trace_record (g : Generic R G) (vm : V ∈ M) (l : n ∈ omega)
    (k : t ∈ prod V V) (dec : Decision P τ V f) (sm : τ ∈ M) (sn : HereditaryName P τ) :
    (∃ z ∈ G, ExcludedAt M t n z.val) ↔
      ∃ a ∈ V, pair t a ∈ val P (restrictFilter P G) τ ∧ ∃ d ∈ M,
        pair a d ∈ r ∧ BoundedRecord M d n ∧ RealizedRecord P G d := by
  have tm := B.transitive (B.space.prod vm vm) k
  have nm := B.transitive B.nat l
  have j := h.generic B.space g
  constructor
  · rintro ⟨z,s,e⟩
    obtain ⟨p,b,i,j',m⟩ := w.entry z
    obtain ⟨v,u,o⟩ := (m.blocked B tm).mp e
    obtain ⟨a,_,y,d,dm,f',le,lim⟩ := m.past n nm v (B.transitive B.nat u) t tm o
    have mm := B.space.pairing (fin_mem.mp m.bits).2.1
      (B.space.pairing (fin_mem.mp m.pos).2.1 (fin_mem.mp m.neg).2.1)
    let q : P.Conditions := ⟨_,m.base⟩
    have t : q ∈ restrictFilter P G := ⟨z,s,q,_,mm,m.code,P.refl _⟩
    exact ⟨a,((dec q _ _).mp y).2.1,dec.sound B.axioms vm sm sn j t y,
      d,dm,f',lim,_,⟨z,s,q,m.code⟩,le⟩
  rintro ⟨a,v,u,d,dm,o,lim,y,⟨z,s,p,ze⟩,le⟩
  obtain ⟨q,⟨e,gs,q',x,_,eq,l'⟩,hit⟩ := (dec.read B.axioms vm sm sn j k v).mp u
  have stable := dec.stable B.axioms vm sm sn
  obtain ⟨b,i,r₁,r₂⟩ := g.directed gs s
  obtain ⟨z',t',_,m⟩ := ground_meet_below B g (blocked_mem B R tm nm) b i (by
    intro x w'
    have se := R.trans (p := x) (q := b) (r := e) w' r₁
    have sz := R.trans (p := x) (q := b) (r := z) w' r₂
    obtain ⟨p',a',i',j',k'⟩ := w.entry x
    let q'' : P.Conditions := ⟨_,k'.base⟩
    have base := P.trans (p := q'') (q := q') (r := q)
      (h.mono x e q'' q' _ _ k'.code eq se) l'
    have rec' := record_trans (record_down w sz ze k'.code) le
    obtain ⟨r',m,_,k'',b,wb,ex⟩ := add_exclusion B w vm k l k' (B.transitive vm v)
      (stable q'' q base _ _ hit) ⟨_,dm,o,rec',lim⟩
    exact ⟨r',m,mem_sep.mpr ⟨r'.property,(k''.blocked B tm).mpr ⟨b,wb,ex⟩⟩⟩)
  exact ⟨z',t',(mem_sep.mp m).2⟩

end IU1634.Internal
