import IU13BNativeRule5SelectedDcp

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

private theorem restrict_map {F X Y Z : V.obj} (fm : V.Map F X Y) (sub : V.sub Z X) :
    ∃ f, V.Map f Z Y ∧ ∀ u, V.mem u Z → ∀ y, V.atPair F u y → V.atPair f u y := by
  obtain ⟨f,r⟩ := V.relate Z Y (V.env F)
    (fun s => V.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change V.Rel Z Y f (V.atPair F) at r
  obtain ⟨m,_⟩ := r.map (fun u uz =>
    ⟨_,(fm.2 _ (sub _ uz)).1,(fm.2 _ (sub _ uz)).2,fun _ _ a => (map_at fm a).symm⟩)
  exact ⟨f,m,fun _ uz _ a => (r.2 _ _ uz (pair_domain fm a).2).mpr a⟩

def token (V : ZFCModel.{0}) (d q b : V.obj) : V.obj :=
  V.ordered d (V.ordered (V.succ q) b)

/-- Restrict the real product stock to the supplied rank region and
successor arities. One arity, domain and payload graph suffices for
both the dated subtype and the longer new token. -/
theorem original_token_stock (V : ZFCModel.{0}) (Region δ Codes : V.obj) :
    ∃ Tokens Dom Arity Payload,
      V.sub Tokens Region ∧ V.Map Dom Tokens δ ∧ V.Map Arity Tokens V.omega ∧
      V.Map Payload Tokens (V.power Codes) ∧
      (∀ u, V.mem u Tokens → ∃ q, V.mem q V.omega ∧ V.atPair Arity u (V.succ q)) ∧
      ∀ d q b, V.mem d δ → V.mem q V.omega → V.sub b Codes → V.mem (token V d q b) Region →
        V.mem (token V d q b) Tokens ∧ V.atPair Dom (token V d q b) d ∧
        V.atPair Arity (token V d q b) (V.succ q) ∧ V.atPair Payload (token V d q b) b := by
  obtain ⟨Fields,fs⟩ := V.cartesian V.omega (V.power Codes)
  obtain ⟨Full,stock⟩ := V.cartesian δ Fields
  obtain ⟨D,Q,B,dm,qm,bm,decode⟩ := native_variable_dcp_fields fs stock
  obtain ⟨U,r⟩ := V.cut Full (push Region (push Q (V.env V.omega)))
    (fun s => V.mem (s 0) (s 1) ∧ ∃ q a, V.mem q (s 3) ∧ a = V.succ q ∧
      V.atPair (s 2) (s 0) a) (by sets16410)
  change ∀ u, V.mem u U ↔ V.mem u Full ∧ V.mem u Region ∧
    ∃ q a, V.mem q V.omega ∧ a = V.succ q ∧ V.atPair Q u a at r
  have sub : V.sub U Full := fun _ x => ((r _).mp x).1
  obtain ⟨Dom,d,dr⟩ := restrict_map dm sub
  obtain ⟨Arity,a,ar⟩ := restrict_map qm sub
  obtain ⟨Payload,p,pr⟩ := restrict_map bm sub
  refine ⟨U,Dom,Arity,Payload,fun _ x => ((r _).mp x).2.1,d,a,p,?_,?_⟩
  · intro u uu
    obtain ⟨q,_,qw,rfl,uq⟩ := ((r _).mp uu).2.2
    exact ⟨q,qw,ar _ uu _ uq⟩
  · intro i q b id qw bc incl
    have sw := V.laws.infinity.1.2 _ qw
    have bp := (V.laws.power_spec _ _).mpr bc
    obtain ⟨di,aq,pb⟩ := decode i (V.succ q) b id sw bp
    have full := (stock _).mpr ⟨i,_,id,(fs _).mpr ⟨_,_,sw,bp,rfl⟩,rfl⟩
    have uu := (r _).mpr ⟨full,incl,q,_,qw,rfl,aq⟩
    exact ⟨uu,dr _ uu _ di,ar _ uu _ aq,pr _ uu _ pb⟩

/-- Language is selected by the same domain and arity as the payload.
The bank can contain all slots. Only free slots below a count. -/
theorem original_token_language
    {Tokens Dom Arity δ Codes Languages F : V.obj}
    (dm : V.Map Dom Tokens δ) (am : V.Map Arity Tokens V.omega)
    (lm : V.Map Languages δ (V.power Codes)) :
    ∃ Lang, V.Map Lang Tokens (V.power Codes) ∧
      ∀ u d a, V.mem u Tokens → V.atPair Dom u d → V.atPair Arity u a →
        ∀ p, V.mem p (V.app Lang u) ↔ V.mem p (V.app Languages d) ∧ Rule5FreeInPrefix V F p a := by
  obtain ⟨Lang,rel⟩ := V.relate Tokens (V.power Codes)
    (push Dom (push Arity (push Languages (V.env F))))
    (fun s => ∃ d a C, V.atPair (s 2) (s 0) d ∧ V.atPair (s 3) (s 0) a ∧
      V.atPair (s 4) d C ∧ ∀ p, V.mem p (s 1) ↔ V.mem p C ∧
        ∀ j, V.atPair (s 5) p j → V.mem j a) (by sets16410)
  change V.Rel Tokens (V.power Codes) Lang (fun u L => ∃ d a C, V.atPair Dom u d ∧
    V.atPair Arity u a ∧ V.atPair Languages d C ∧
    ∀ p, V.mem p L ↔ V.mem p C ∧ Rule5FreeInPrefix V F p a) at rel
  obtain ⟨m,read⟩ := rel.map (by
    intro u uu
    have d := dm.2 _ uu
    have a := am.2 _ uu
    have l := lm.2 _ d.1
    obtain ⟨L,r⟩ := V.cut (V.app Languages (V.app Dom u)) (push F (V.env (V.app Arity u)))
      (fun s => ∀ j, V.atPair (s 1) (s 0) j → V.mem j (s 2)) (by sets16410)
    have lp := (V.laws.power_spec Codes _).mpr (show V.sub L Codes from fun p hp =>
      (V.laws.power_spec _ _).mp l.1 _ ((r _).mp hp).1)
    refine ⟨L,lp,⟨_,_,_,d.2,a.2,l.2,r⟩,?_⟩
    rintro L' _ ⟨d',a',C',hd,ha,hc,h⟩
    rw [← map_at lm hc,← map_at dm hd,← map_at am ha] at h
    exact V.laws.ext _ _ (fun p => (h p).trans (r p).symm))
  refine ⟨Lang,m,?_⟩
  intro u d a uu hd ha
  obtain ⟨d',a',C',dd,aa,cc,c⟩ := read _ uu
  rw [← map_at lm cc,← map_at dm dd,← map_at am aa,map_at dm hd,map_at am ha] at c
  exact c

end IU13B1.RankClock.Rule5
