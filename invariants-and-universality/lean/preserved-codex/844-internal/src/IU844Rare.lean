import IU844OneRound
/-! A one-coordinate form of the sparse incidence argument.
A report tests an integer at coordinate n and can involve at most one
(n+1)-bit cylinder for this integer. No measurability of the domain A
or its images is used. -/
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c q τ Y B A g n x r s t coin : M} {R : M → M → M → Prop}
set_option maxHeartbeats 26500000
set_option maxRecDepth 8000

def Rare (w c : M) (R : M → M → M → Prop) : Prop :=
  Internal₃ R ∧
  (∀ n x r, n ∈ᵐ w → x ∈ᵐ w → r ∈ᵐ c → R n x r →
    ∃ j, j ∈ᵐ w ∧ Stable c R n x r j) ∧
  ∀ n d x r s, n ∈ᵐ w → Succ n d → x ∈ᵐ w → r ∈ᵐ c → s ∈ᵐ c →
    R n x r → R n x s → PrefixEq r s d

def TraceAt (w c A g : M) (R : M → M → M → Prop) (n r t : M) : Prop :=
  ∃ a v i j x, a ∈ᵐ A ∧ App g a v ∧ i ∈ᵐ w ∧ j ∈ᵐ w ∧
    PrefixEq a t i ∧ Agreement w A g a v i n ∧ App v n x ∧ Stable c R n x r j

def Often (w : M) (P : M → M → Prop) (v : M) : Prop :=
  ∀ k, k ∈ᵐ w → ∃ n x, n ∈ᵐ w ∧ Sub k n ∧ App v n x ∧ P n x

theorem FO.traceAt (w c A g : M) (dr : Internal₃ R) : Internal₃ (TraceAt w c A g R) := by
  intro α n r t hn hr ht
  unfold TraceAt Stable
  have hn₆ := FO.lift (FO.lift₅ hn)
  have hr₆ := FO.lift (FO.lift₅ hr)
  repeat' first | apply FO.agreement | apply FO.pref | apply dr | in_step

theorem TraceAt.near (h : TraceAt w c A g R n r t) :
    ∃ j i, j ∈ᵐ w ∧ i ∈ᵐ w ∧ ∀ s u, PrefixEq r s j → PrefixEq t u i →
      TraceAt w c A g R n s u := by
  obtain ⟨a,v,i,j,x,ha,hv,hi,hj,eq,agree,vx,stable⟩ := h
  exact ⟨j,i,hj,hi,fun s u rs tu =>
    ⟨a,v,i,j,x,ha,hv,hi,hj,eq.trans tu,agree,vx,fun y yc sy => stable y yc (rs.trans sy)⟩⟩

theorem TraceAt.share {d : M} (h : TraceAt w c A g R n r t)
    (p : TraceAt w c A g R n s t) (zf : ZF M) (hw : Omega w)
    (read : ReadsAll w B A g) (rare : Rare w c R)
    (hn : n ∈ᵐ w) (sd : Succ n d) (rc : r ∈ᵐ c) (sc : s ∈ᵐ c) : PrefixEq r s d := by
  obtain ⟨a,v,i,j,x,ha,hv,hi,_,eq,agree,vx,stable⟩ := h
  obtain ⟨b,u,l,m,y,hb,hu,hl,_,eq',agree',uy,stable'⟩ := p
  have mv := (read.2 a v ha hv).1
  have mu := (read.2 b u hb hu).1
  have xy : x = y := by
    rcases zf.comparable hw hi hl with il|li
    · exact mu.1.unique ((agree b u hb hu (eq.trans (eq'.shorten il).symm)
        n hn (.inr rfl) x).1 vx) uy
    · exact mv.1.unique vx ((agree' a v ha hv (eq'.trans (eq.shorten li).symm)
        n hn (.inr rfl) y).1 uy)
  subst y
  exact rare.2.2 n d x r s hn sd (mv.2 n x hn vx) rc sc
    (stable r rc (.refl _ _)) (stable' s sc (.refl _ _))

theorem Rare.thin (rare : Rare w c R) (zf : ZF M)
    (hw : Omega w) (hc : Cantor w c) (hf : Fair w c coin)
    (hz : RawZero w c coin q τ) (dom : Outside w c B A)
    (read : ReadsAll w B A g) (cont : ContinuousRead w A g) :
    ∃ r E, r ∈ᵐ c ∧ Small q τ E ∧ ∀ t v, t ∈ᵐ A → App g t v →
      Often w (fun n x => R n x r) v → t ∈ᵐ E := by
  obtain ⟨P,hP⟩ := zf.product c c
  let Q := fun n b => ∃ r t, Ordered r t b ∧ TraceAt w c A g R n r t
  have dQ : Internal₂ Q := by
    intro α n b hn hb
    have d : Internal₃ (TraceAt w c A g R) := FO.traceAt w c A g rare.1
    unfold Q
    repeat' first | apply d | in_step
  obtain ⟨F,gf,rep⟩ := zf.boundedGraph Q w P dQ
  have atPair : ∀ n U r t, App F n U → r ∈ᵐ c → t ∈ᵐ c →
      (App U r t ↔ TraceAt w c A g R n r t) := by
    intro n U r t app hr ht
    have rel := (rep n (gf.domain app) U).1 app
    constructor
    · rintro ⟨p,hp,ord⟩
      obtain ⟨_,s,u,o,h⟩ := (rel p).1 hp
      obtain ⟨rfl,rfl⟩ := ord.inj o
      exact h
    · intro h
      obtain ⟨p,o⟩ := zf.ordered r t
      exact ⟨p,(rel p).2 ⟨(hP p).2 ⟨r,t,hr,ht,o⟩,r,t,o,h⟩,o⟩
  have op : ∀ n U, n ∈ᵐ w → App F n U → OpenSquare w c U := by
    intro n U hn app
    refine ⟨fun p hp => (hP p).1 ((((rep n hn U).1 app) p).1 hp).1,?_⟩
    intro r t hr ht a
    obtain ⟨i,j,hi,hj,near⟩ := ((atPair n U r t app hr ht).1 a).near
    exact ⟨i,j,hi,hj,fun s u hs hu rs tu => (atPair n U s u app hs hu).2 (near s u rs tu)⟩
  have single : SingleBudget w c coin F := by
    intro n U t hn app ht
    obtain ⟨d,sd,dw⟩ := hw.1.2 n hn
    have level : Level w c coin d U := by
      refine hf.cylinderBudget zf hw (op n U hn app) dw ?_
      intro r s u rc sc uc a b
      exact ((atPair n U r u app rc uc).1 a).share ((atPair n U s u app sc uc).1 b)
        zf hw read rare hn sd rc sc
    obtain ⟨H,a,v,hH,ha,dv,sub⟩ := level.2 t ht
    exact ⟨d,H,a,v,sd,hH,ha,dv,sub⟩
  obtain ⟨r,E,rc,small,e⟩ := infinitelySmall zf hw hf hz op (single.geometric zf hw hc hf gf)
  refine ⟨r,E,rc,small,?_⟩
  intro t v ta tv oft
  have tc := ((dom t).1 ta).1
  refine (e t).2 ⟨tc,?_⟩
  intro k kw
  obtain ⟨n,x,hn,kn,vx,hit⟩ := oft k kw
  obtain ⟨U,hu⟩ := gf.total hn
  obtain ⟨i,hi,agree⟩ := Agreement.of_continuous cont hw ta tv hn
  obtain ⟨j,hj,stable⟩ := rare.2.1 n x r hn ((read.2 t v ta tv).1.2 n x hn vx) rc hit
  exact ⟨n,U,hn,kn,hu,(atPair n U r t hu rc tc).2
    ⟨t,v,i,j,x,ta,tv,hi,hj,.refl _ _,agree,vx,stable⟩⟩

end IU844
