import IU11121MaximalChain
/-! Ultrafilters constructed on the internal power set. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}

def Proper (V : ZFCModel.{0}) (x f : V.obj) :=
  V.mem x f ∧ (∀ a, V.mem a f → V.sub a x ∧ ∃ r, V.mem r a) ∧
  ∀ a b c, V.mem a f → V.mem b f → V.sub c x →
    (∀ r, V.mem r a → V.mem r b → V.mem r c) → V.mem c f

def Ultra (V : ZFCModel.{0}) (x f : V.obj) :=
  Proper V x f ∧ ∀ a, V.sub a x → (∀ b, V.mem b f → ∃ r, V.mem r b ∧ V.mem r a) → V.mem a f

theorem dProper (V : ZFCModel.{0}) (x f : Nat) : V.D (fun z => Proper V (z x) (z f)) := by
  unfold Proper
  sets16410

theorem inherited (pr : Proper V x f) (ha : V.mem a f) (bx : V.sub b x)
    (sub : V.sub a b) : V.mem b f :=
  pr.2.2 a a b ha ha bx (fun r h _ => sub r h)

theorem ultra (pr : Proper V x f) : ∃ g, V.sub f g ∧ Ultra V x g := by
  obtain ⟨G,r⟩ := V.cut (V.power (V.power x)) (push f (V.env x))
    (fun z => V.sub (z 1) (z 0) ∧ Proper V (z 2) (z 0)) ((D.sub V 1 0).both (dProper V 2 0))
  have read (g) : V.mem g G ↔ V.sub f g ∧ Proper V x g := by
    refine (r g).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
    exact (V.laws.power_spec _ _).mpr fun a ha =>
      (V.laws.power_spec _ _).mpr (h.2.2.1 a ha).1
  have chains (c) (cg : V.sub c G) (line : Line V c) (ne : ∃ z, V.mem z c) :
      V.mem (V.sUnion c) G := by
    obtain ⟨z,hz⟩ := ne
    have h (w) (hw : V.mem w c) := (read w).mp (cg w hw)
    have sub := join_sub (V := V) (h _ hz).1 (le_sup (sup_rule V c) hz)
    refine (read _).mpr ⟨sub,sub x pr.1,?_,?_⟩
    · intro a m
      obtain ⟨w,hw,e⟩ := (V.laws.union_spec _ _).mp m
      exact (h _ hw).2.2.1 _ e
    · intro a b d ha hb dx cap
      obtain ⟨u,hu,au⟩ := (V.laws.union_spec _ _).mp ha
      obtain ⟨v,hv,bv⟩ := (V.laws.union_spec _ _).mp hb
      rcases line u v hu hv with l|l
      · exact le_sup (sup_rule V c) hv _ ((h _ hv).2.2.2 _ _ _ (l a au) bv dx cap)
      · exact le_sup (sup_rule V c) hu _ ((h _ hu).2.2.2 _ _ _ au (l b bv) dx cap)
  obtain ⟨g,hg,big⟩ := maximal (V := V) ((read f).mpr ⟨fun _ h => h,pr⟩)
    (fun z h => ((read z).mp h).1) chains
  obtain ⟨fg,p⟩ := (read g).mp hg
  refine ⟨g,fg,p,?_⟩
  intro a ax meets
  obtain ⟨T,h⟩ := V.cut (V.power x) (push g (V.env a))
    (fun z => ∃ b, V.mem b (z 1) ∧ ∀ t, V.mem t b → V.mem t (z 2) → V.mem t (z 0))
    (by int16410)
  have get (w) : V.mem w T ↔ V.sub w x ∧ ∃ b, V.mem b g ∧
      ∀ t, V.mem t b → V.mem t a → V.mem t w :=
    (h w).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  have gt : V.sub g T := fun b hb =>
    (get b).mpr ⟨(p.2.1 b hb).1,b,hb,fun _ t _ => t⟩
  have proper : Proper V x T := by
    refine ⟨gt _ p.1,?_,?_⟩
    · intro w hw
      obtain ⟨wx,b,bg,c⟩ := (get _).mp hw
      obtain ⟨z,m,n⟩ := meets b bg
      exact ⟨wx,z,c z m n⟩
    · intro u v d hu hv dx cover
      obtain ⟨_,b,bg,cb⟩ := (get _).mp hu
      obtain ⟨_,c,cg,cc⟩ := (get _).mp hv
      obtain ⟨w,hw⟩ := Forcing.intersection V.laws b c
      have wg := p.2.2 b c w bg cg
        (fun r m => (p.2.1 _ bg).1 _ ((hw r).mp m).1) (fun r l n => (hw r).mpr ⟨l,n⟩)
      exact (get d).mpr ⟨dx,w,wg,fun r m n => cover r
        (cb _ ((hw _).mp m).1 n) (cc _ ((hw _).mp m).2 n)⟩
  have eq := big T ((read _).mpr ⟨join_sub (V := V) fg gt,proper⟩) gt
  exact eq ▸ (get a).mpr ⟨ax,x,p.1,fun _ _ l => l⟩

theorem ultra_split (pf : Ultra V x f) (aX : V.sub a x) (bX : V.sub b x)
    (covers : ∀ r, V.mem r x → V.mem r a ∨ V.mem r b) :
    V.mem a f ∨ V.mem b f := by
  by_cases h : V.mem a f
  · exact .inl h
  apply Or.inr
  have no := mt (pf.2 a aX) h
  obtain ⟨c,hc,bad⟩ := not_forall.mp no |>.imp fun _ => not_imp.mp
  exact inherited pf.1 hc bX (fun r m =>
    (covers r ((pf.1.2.1 c hc).1 _ m)).resolve_left fun t => bad ⟨r,m,t⟩)

end IU11121.ProductSpace
